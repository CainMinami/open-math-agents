import OMAStatements.S_mo_364658
-- Earlier partial proof by: gpt-6.3-astra

namespace MO364658

theorem pow_reg {P : Type*} [CommRing P] [IsDomain P] {w t : P} (hw : w ≠ 0)
    (hreg : ∀ a b : P, t * a = w * b → ∃ c, a = w * c) (m n : ℕ) :
    ∀ a b : P, t ^ m * a = w ^ n * b → ∃ c, a = w ^ n * c := by
  have h1 : ∀ m : ℕ, ∀ a b : P, t ^ m * a = w * b → ∃ c, a = w * c := by
    intro m
    induction m with
    | zero => exact fun a b h => ⟨b, by simpa using h⟩
    | succ m ih =>
      intro a b h
      obtain ⟨c, hc⟩ := hreg (t ^ m * a) b (by rw [← h]; ring)
      exact ih a c hc
  induction n with
  | zero => exact fun a b _ => ⟨a, by simp⟩
  | succ n ih =>
    intro a b h
    obtain ⟨a', rfl⟩ := h1 m a (w ^ n * b) (by rw [h]; ring)
    obtain ⟨c, rfl⟩ := ih a' b (mul_left_cancel₀ hw (by linear_combination h))
    exact ⟨c, by ring⟩

theorem minpoly_smul_field {K L : Type*} [Field K] [Field L] [Algebra K L] {r : K} (hr : r ≠ 0)
    {x : L} (hx : IsIntegral K x) : minpoly K (r • x) = (minpoly K x).scaleRoots r :=
  IsIntegrallyClosed.minpoly_smul hr hx

theorem isIntegral_of_mul {P R : Type*} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing R] [IsDomain R] [Algebra P R] (hinj : Function.Injective (algebraMap P R))
    (w t : P) (hw : w ≠ 0) (ht : t ≠ 0)
    (hreg : ∀ a b : P, t * a = w * b → ∃ c, a = w * c) (e : R)
    (h1 : IsIntegral P (algebraMap P R w * e)) (h2 : IsIntegral P (algebraMap P R t * e)) :
    IsIntegral P e := by
  have : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective P R).2 hinj
  let K := FractionRing P
  let L := FractionRing R
  let _ : Algebra K L := FractionRing.liftAlgebra P L
  have _ : IsScalarTower P K L := FractionRing.isScalarTower_liftAlgebra P L
  have hPK : Function.Injective (algebraMap P K) := IsFractionRing.injective P K
  have hRL : Function.Injective (algebraMap R L) := IsFractionRing.injective R L
  obtain ⟨x, hxe⟩ : ∃ x : L, x = algebraMap R L e := ⟨_, rfl⟩
  have hsm : ∀ r : P, algebraMap R L (algebraMap P R r * e) = algebraMap P K r • x := by
    intro r
    rw [hxe, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply P R L,
      ← IsScalarTower.algebraMap_apply P K L]
  have hwK : algebraMap P K w ≠ 0 := fun h => hw (hPK (by rw [h, map_zero]))
  have hx : IsIntegral K x := by
    have h3 : IsIntegral K (algebraMap P K w • x) := by
      rw [← hsm]
      exact (h1.map (IsScalarTower.toAlgHom P R L)).tower_top
    have h4 := h3.smul (algebraMap P K w)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hwK, one_smul] at h4
  have key : ∀ r : P, r ≠ 0 → IsIntegral P (algebraMap P R r * e) → ∀ n, ∃ a : P,
      algebraMap P K a = (minpoly K x).coeff n *
        algebraMap P K r ^ ((minpoly K x).natDegree - n) := by
    intro r hr h n
    have hrK : algebraMap P K r ≠ 0 := fun h => hr (hPK (by rw [h, map_zero]))
    have e1 := minpoly.isIntegrallyClosed_eq_field_fractions K L h
    rw [hsm, minpoly_smul_field hrK hx] at e1
    refine ⟨(minpoly P (algebraMap P R r * e)).coeff n, ?_⟩
    rw [← Polynomial.coeff_map, ← e1, Polynomial.coeff_scaleRoots]
  have hcoeff : ∀ n, ∃ a : P, algebraMap P K a = (minpoly K x).coeff n := by
    intro n
    obtain ⟨a, ha⟩ := key w hw h1 n
    obtain ⟨b, hb⟩ := key t ht h2 n
    obtain ⟨c, rfl⟩ := pow_reg hw hreg ((minpoly K x).natDegree - n)
      ((minpoly K x).natDegree - n) a b (hPK (by
        rw [map_mul, map_mul, ha, hb, map_pow, map_pow]; ring))
    refine ⟨c, mul_right_cancel₀ (pow_ne_zero ((minpoly K x).natDegree - n) hwK) ?_⟩
    rw [← ha, map_mul, map_pow, mul_comm]
  have hl : minpoly K x ∈ Polynomial.lifts (algebraMap P K) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => hcoeff n
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic hx)
  refine ⟨q, hqm, hRL ?_⟩
  have h5 : Polynomial.aeval x (q.map (algebraMap P K)) = 0 := by rw [hq, minpoly.aeval]
  rw [Polynomial.aeval_map_algebraMap] at h5
  rw [map_zero, ← h5, hxe, ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply]

theorem dvd_of_mul_eq {P R : Type*} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing R] [IsDomain R] [Algebra P R] (hinj : Function.Injective (algebraMap P R))
    (p t : P) (hp : IsUnit (algebraMap P R p)) (ht : t ≠ 0)
    (hreg : ∀ a b : P, t * a = p * b → ∃ c, a = p * c) (b c : integralClosure P R)
    (h : algebraMap P (integralClosure P R) t * b = algebraMap P (integralClosure P R) p * c) :
    ∃ d, b = algebraMap P (integralClosure P R) p * d := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hp.ne_zero (map_zero _)
  obtain ⟨u, hu⟩ := hp
  have h' : algebraMap P R t * (b : R) = algebraMap P R p * (c : R) := congr_arg Subtype.val h
  have h1 : algebraMap P R p * (↑u⁻¹ * (b : R)) = b := by
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  have h2 : algebraMap P R t * (↑u⁻¹ * (b : R)) = c := by
    rw [mul_left_comm, h', ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  have h3 := isIntegral_of_mul hinj p t hp0 ht hreg (↑u⁻¹ * (b : R)) (by rw [h1]; exact b.2)
    (by rw [h2]; exact c.2)
  exact ⟨⟨_, h3⟩, Subtype.ext h1.symm⟩

theorem finite_integralClosure {P R : Type*} [CommRing P] [IsDomain P] [IsNoetherianRing P]
    [IsIntegrallyClosed P] [CharZero P] [CommRing R] [IsDomain R] [Algebra P R]
    (hinj : Function.Injective (algebraMap P R)) (w : P) (hw : w ≠ 0) (s : Finset R)
    (hs : ∀ r : R, ∃ n : ℕ, w ^ n • r ∈ Submodule.span P (s : Set R)) :
    Module.Finite P (integralClosure P R) := by
  have : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective P R).2 hinj
  let K := FractionRing P
  let L := FractionRing R
  let _ : Algebra K L := FractionRing.liftAlgebra P L
  have _ : IsScalarTower P K L := FractionRing.isScalarTower_liftAlgebra P L
  have hPK : Function.Injective (algebraMap P K) := IsFractionRing.injective P K
  have hRL : Function.Injective (algebraMap R L) := IsFractionRing.injective R L
  have hwK : algebraMap P K w ≠ 0 := fun h => hw (hPK (by rw [h, map_zero]))
  let M : Submodule K L := Submodule.span K (algebraMap R L '' (s : Set R))
  have hM : ∀ r : R, algebraMap R L r ∈ M := by
    intro r
    obtain ⟨n, hn⟩ := hs r
    have h1 := Submodule.mem_map_of_mem (f := (IsScalarTower.toAlgHom P R L).toLinearMap) hn
    rw [Submodule.map_span] at h1
    have h0 : Submodule.span P (algebraMap R L '' (s : Set R)) ≤ M.restrictScalars P :=
      Submodule.span_le.2 fun y hy => Submodule.subset_span hy
    have h2 : algebraMap R L (w ^ n • r) ∈ M := h0 h1
    have h3 : algebraMap R L r = (algebraMap P K w ^ n)⁻¹ • algebraMap R L (w ^ n • r) := by
      rw [Algebra.smul_def (w ^ n) r, map_mul, ← IsScalarTower.algebraMap_apply P R L,
        IsScalarTower.algebraMap_apply P K L, ← Algebra.smul_def, smul_smul, map_pow,
        inv_mul_cancel₀ (pow_ne_zero n hwK), one_smul]
    rw [h3]
    exact M.smul_mem _ h2
  have hMf : FiniteDimensional K M :=
    Module.Finite.span_of_finite K (s.finite_toSet.image _)
  let S : Subalgebra K L := Algebra.adjoin K (Set.range (algebraMap R L))
  have hS : Subalgebra.toSubmodule S ≤ M := by
    change Subalgebra.toSubmodule (Algebra.adjoin K (Set.range (algebraMap R L))) ≤ M
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    have h1 : Submonoid.closure (Set.range (algebraMap R L)) ≤
        MonoidHom.mrange (algebraMap R L : R →* L) :=
      Submonoid.closure_le.2 (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)
    intro y hy
    obtain ⟨r, rfl⟩ := h1 hy
    exact hM r
  have hSf : FiniteDimensional K (Subalgebra.toSubmodule S) :=
    Submodule.finiteDimensional_of_le hS
  have hSf' : FiniteDimensional K S := hSf
  have hR : ∀ r : R, algebraMap R L r ∈ S := fun r => Algebra.subset_adjoin ⟨r, rfl⟩
  have htop : ∀ y : L, y ∈ S := by
    intro y
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) y
    rw [div_eq_mul_inv]
    refine S.mul_mem (hR a) ?_
    have h1 : IsAlgebraic K ((⟨algebraMap R L b, hR b⟩ : S) : L) :=
      ((Algebra.IsIntegral.isIntegral (R := K) (⟨algebraMap R L b, hR b⟩ : S)).map
        S.val).isAlgebraic
    exact S.inv_mem_of_algebraic h1
  have hLf : FiniteDimensional K L :=
    ⟨Submodule.fg_def.2 ⟨_, s.finite_toSet.image (algebraMap R L),
      eq_top_iff.2 fun y _ => hS (htop y)⟩⟩
  have : CharZero K := charZero_of_injective_algebraMap hPK
  have h6 : Module.Finite P (integralClosure P L) :=
    IsIntegralClosure.finite P K L (integralClosure P L)
  refine Module.Finite.of_injective
    ((IsScalarTower.toAlgHom P R L).mapIntegralClosure).toLinearMap ?_
  intro a b hab
  exact Subtype.ext (hRL (congr_arg Subtype.val hab))

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

theorem isIntegral_of_charts {Z : Scheme.{0}} (W : Z.Opens) [hWi : IsIntegral W.toScheme]
    {ι : Type*} (V : ι → Z.Opens) (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    (s : ∀ i, Γ(Z, V i)) (hs : ∀ i b, s i * b = 0 → b = 0)
    (hW : ∀ i, Z.basicOpen (s i) ≤ W) : IsIntegral Z := by
  have hmem : ∀ x : Z, ∃ i, x ∈ V i := by
    intro x
    have hx : x ∈ ⨆ i, V i := by rw [hcov]; trivial
    exact Opens.mem_iSup.1 hx
  have hGred : ∀ i, _root_.IsReduced Γ(Z, V i) := by
    intro i
    have h1 : AlgebraicGeometry.IsReduced (Z.basicOpen (s i)).toScheme :=
      isReduced_of_isOpenImmersion (Z.homOfLE (hW i))
    have h2 : _root_.IsReduced Γ(Z, Z.basicOpen (s i)) :=
      isReduced_of_injective (Z.basicOpen (s i)).topIso.inv.hom
        (Z.basicOpen (s i)).topIso.symm.commRingCatIsoToRingEquiv.injective
    have h3 := (hV i).isLocalization_basicOpen (s i)
    refine isReduced_of_injective (algebraMap Γ(Z, V i) Γ(Z, Z.basicOpen (s i)))
      (IsLocalization.injective _ (M := Submonoid.powers (s i)) ?_)
    refine Submonoid.powers_le.2 (mem_nonZeroDivisors_iff.2 ⟨fun b hb => hs i b hb, fun b hb => hs i b (by rw [mul_comm]; exact hb)⟩)
  have hred : AlgebraicGeometry.IsReduced Z := by
    have h1 : ∀ i, AlgebraicGeometry.IsReduced ((Z.openCoverOfIsOpenCover V hcov).X i) := by
      intro i
      have h2 : IsAffine (V i).toScheme := hV i
      have h2' : _root_.IsReduced Γ(Z, V i) := hGred i
      have h3 : _root_.IsReduced Γ((V i).toScheme, ⊤) :=
        isReduced_of_injective (V i).topIso.hom.hom
          (V i).topIso.commRingCatIsoToRingEquiv.injective
      exact isReduced_of_isAffine_isReduced (V i).toScheme
    exact IsReduced.of_openCover Z (Z.openCoverOfIsOpenCover V hcov)
  have key : ∀ O : Set Z, IsOpen O → O.Nonempty → ∃ x : W.toScheme, W.ι x ∈ O := by
    rintro O hO ⟨x, hx⟩
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨g, hg, hxg⟩ := (hV i).exists_basicOpen_le (V := ⟨O, hO⟩) ⟨x, hx⟩ hi
    by_contra hne
    have h1 : Z.basicOpen (g * s i) = ⊥ := by
      rw [Scheme.basicOpen_mul, eq_bot_iff]
      intro y hy
      exact (hne ⟨⟨y, hW i hy.2⟩, hg hy.1⟩).elim
    have h2 : g * s i = 0 := (basicOpen_eq_bot_iff _).1 h1
    have h3 : g = 0 := hs i g (by rw [mul_comm]; exact h2)
    rw [h3, Scheme.basicOpen_zero] at hxg
    simp at hxg
  have hirr : IrreducibleSpace Z := by
    have hW2 : IrreducibleSpace W.toScheme := inferInstance
    have h4 : PreirreducibleSpace Z := by
      constructor
      rintro u v hu hv ⟨x, -, hx⟩ ⟨y, -, hy⟩
      obtain ⟨x', hx'⟩ := key u hu ⟨x, hx⟩
      obtain ⟨y', hy'⟩ := key v hv ⟨y, hy⟩
      obtain ⟨a, ha, hb⟩ := nonempty_preirreducible_inter
        (hu.preimage W.ι.continuous) (hv.preimage W.ι.continuous) ⟨x', hx'⟩ ⟨y', hy'⟩
      exact ⟨W.ι a, trivial, ha, hb⟩
    have h5 : Nonempty Z := ⟨W.ι hW2.toNonempty.some⟩
    exact { h4 with toNonempty := h5 }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

theorem geometricallyIntegral_of_charts {k : Type} [Field k] {Z : Scheme.{0}}
    (z : Z ⟶ Spec (.of k)) (W : Z.Opens) (hWi : GeometricallyIntegral (W.ι ≫ z))
    {ι : Type*} (V : ι → Z.Opens) (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    (s : ∀ i, Γ(Z, V i)) (hs : ∀ i b, s i * b = 0 → b = 0)
    (hW : ∀ i, Z.basicOpen (s i) ≤ W) : GeometricallyIntegral z := by
  refine ⟨fun K _ y Z' fst snd h => ?_⟩
  have h1 : Flat fst := MorphismProperty.of_isPullback h.flip inferInstance
  have h2 : IsAffineHom fst := MorphismProperty.of_isPullback h.flip inferInstance
  have h3 : IsIntegral (fst ⁻¹ᵁ W).toScheme :=
    hWi.geometrically_isIntegral y (fst ∣_ W) ((fst ⁻¹ᵁ W).ι ≫ snd)
      ((isPullback_morphismRestrict fst W).paste_vert h)
  refine isIntegral_of_charts (fst ⁻¹ᵁ W) (fun i => fst ⁻¹ᵁ V i) (fun i => (hV i).preimage fst)
    (fst.iSup_preimage_eq_top hcov) (fun i => fst.app (V i) (s i)) ?_ ?_
  · intro i b hb
    have h4 : (fst.app (V i)).hom.Flat := by
      rw [Scheme.Hom.app_eq_appLE]
      exact fst.flat_appLE (hV i) ((hV i).preimage fst) le_rfl
    algebraize [(fst.app (V i)).hom]
    have h5 : IsSMulRegular Γ(Z', fst ⁻¹ᵁ V i) (s i) :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_iff.2 ⟨fun b hb => hs i b hb, fun b hb => hs i b (by rw [mul_comm]; exact hb)⟩)
    refine h5 ?_
    simp only [smul_zero]
    rw [Algebra.smul_def]
    exact hb
  · intro i
    rw [← Scheme.preimage_basicOpen]
    exact fst.preimage_mono (hW i)

theorem special_app {p : ℕ} [Fact p.Prime] {N : Scheme.{0}} (r : N ⟶ Spec (.of ℤ_[p]))
    {V : N.Opens} (hV : IsAffineOpen V) :
    Function.Surjective ((pullback.fst r (Spec.map (CommRingCat.ofHom
      (PadicInt.toZMod : ℤ_[p] →+* ZMod p)))).app V) ∧
    ∀ b : Γ(N, V), (pullback.fst r (Spec.map (CommRingCat.ofHom
      (PadicInt.toZMod : ℤ_[p] →+* ZMod p)))).app V b = 0 ↔ ∃ d, b = (p : Γ(N, V)) * d := by
  have hsurj : Function.Surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) :=
    ZMod.ringHom_surjective _
  set c : Spec (.of (ZMod p)) ⟶ Spec (.of ℤ_[p]) :=
    Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) with hcdef
  have hc : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _ hsurj
  refine ⟨Scheme.Hom.app_surjective _ V hV, fun b => ⟨fun hb => ?_, ?_⟩⟩
  · have hUY : (pullback.fst r c) ⁻¹ᵁ V =
        (pullback.fst r c) ⁻¹ᵁ V ⊓ (pullback.snd r c) ⁻¹ᵁ ⊤ := by simp
    have hpo := (isIso_pushoutSection_iff (IsPullback.of_hasPullback r c) (US := ⊤) (UT := ⊤)
      (UX := V) le_top le_top hUY).1 (isIso_pushoutSection_of_isAffineOpen _ _ _ _
        (isAffineOpen_top _) (isAffineOpen_top _) hV)
    let Q := Γ(N, V) ⧸ Ideal.span {(p : Γ(N, V))}
    let g : ℤ_[p] →+* Q := ((Ideal.Quotient.mk (Ideal.span {(p : Γ(N, V))})).comp
      (r.appLE ⊤ V le_top).hom).comp (Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom
    have hg : RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) ≤ RingHom.ker g := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast,
        ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : Γ(N, V))}))]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    let l : ZMod p →+* Q := RingHom.liftOfSurjective _ hsurj ⟨g, hg⟩
    have hl : ∀ x : ℤ_[p], l (PadicInt.toZMod x) = g x := fun x =>
      RingHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hsurj) ⟨g, hg⟩ x
    have w : r.appLE ⊤ V le_top ≫
        CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : Γ(N, V))})) =
        c.appLE ⊤ ⊤ le_top ≫ ((Scheme.ΓSpecIso (.of (ZMod p))).hom ≫ CommRingCat.ofHom l) := by
      rw [← cancel_epi (Scheme.ΓSpecIso (.of ℤ_[p])).inv]
      have h1 : c.appLE ⊤ ⊤ le_top = c.appTop := Scheme.Hom.appLE_eq_app c
      have h2 : c.appTop ≫ (Scheme.ΓSpecIso (.of (ZMod p))).hom =
          (Scheme.ΓSpecIso (.of ℤ_[p])).hom ≫ CommRingCat.ofHom PadicInt.toZMod :=
        Scheme.ΓSpecIso_naturality _
      rw [h1, reassoc_of% h2, Iso.inv_hom_id_assoc]
      ext x
      exact (hl x).symm
    have h3 : (((pullback.fst r c).appLE V ((pullback.fst r c) ⁻¹ᵁ V) (by simp)) ≫
        hpo.desc _ _ w) b = Ideal.Quotient.mk (Ideal.span {(p : Γ(N, V))}) b := by
      rw [hpo.inl_desc]
      rfl
    rw [CommRingCat.comp_apply] at h3
    have h4 : (pullback.fst r c).appLE V ((pullback.fst r c) ⁻¹ᵁ V) (by simp) b = 0 :=
      (congrArg (fun φ => φ b) (Scheme.Hom.appLE_eq_app (pullback.fst r c) (U := V))).trans hb
    have h5 : ∀ y : Γ(pullback r c, (pullback.fst r c) ⁻¹ᵁ V), y = 0 →
        hpo.desc _ _ w y = 0 := by
      rintro _ rfl
      exact map_zero _
    exact Ideal.mem_span_singleton.1
      (Ideal.Quotient.eq_zero_iff_mem.1 (h3.symm.trans (h5 _ h4)))
  · rintro ⟨d, rfl⟩
    let ψ : ZMod p →+* Γ(pullback r c, (pullback.fst r c) ⁻¹ᵁ V) :=
      ((pullback.snd r c).appLE ⊤ _ le_top).hom.comp (Scheme.ΓSpecIso (.of (ZMod p))).inv.hom
    have h1 : ((p : ℕ) : Γ(pullback r c, (pullback.fst r c) ⁻¹ᵁ V)) = 0 := by
      rw [← map_natCast ψ, ZMod.natCast_self, map_zero]
    rw [map_mul, map_natCast, h1, zero_mul]

theorem hom_spec_zmod {n : ℕ} {X : Scheme.{0}} (a b : X ⟶ Spec (.of (ZMod n))) : a = b := by
  refine ext_of_isAffine ?_
  rw [← cancel_epi (Scheme.ΓSpecIso (.of (ZMod n))).inv]
  exact CommRingCat.hom_ext (RingHom.ext_zmod _ _)

theorem geometricallyIntegral_of_poly {p : ℕ} [Fact p.Prime] {g : ℕ} {S : Scheme.{0}}
    {W : S.Opens} (hW : IsAffineOpen W) (ψ : Γ(S, W) ≃+* MvPolynomial (Fin g) (ZMod p))
    (z : W.toScheme ⟶ Spec (.of (ZMod p))) : GeometricallyIntegral z := by
  let e : W.toScheme ≅ 𝔸(Fin g; Spec (.of (ZMod p))) :=
    hW.isoSpec ≪≫ (Scheme.Spec.mapIso ψ.toCommRingCatIso.op).symm ≪≫
      (AffineSpace.SpecIso (Fin g) (.of (ZMod p))).symm
  rw [hom_spec_zmod z (e.hom ≫ (𝔸(Fin g; Spec (.of (ZMod p))) ↘ Spec (.of (ZMod p))))]
  have hx : GeometricallyIntegral (𝔸(Fin g; Spec (.of (ZMod p))) ↘ Spec (.of (ZMod p))) :=
    inferInstance
  have hpb : IsPullback e.hom (e.hom ≫ (𝔸(Fin g; Spec (.of (ZMod p))) ↘ Spec (.of (ZMod p))))
      (𝔸(Fin g; Spec (.of (ZMod p))) ↘ Spec (.of (ZMod p))) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral) hpb hx

theorem modelB_special {p : ℕ} [Fact p.Prime] {A Y : Scheme.{0}} (π : A ⟶ Spec (.of ℚ_[p]))
    (q : Y ⟶ Spec (.of ℤ_[p])) (f : A ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [IsIntegral A]
    {ι : Type*} (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤) (i0 : ι)
    (t : ∀ i, Γ(Y, U i)) (ht0 : ∀ i, t i ≠ 0) (ht : ∀ i, U i0 ⊓ U i = Y.basicOpen (t i))
    (hdom : ∀ i, IsDomain Γ(Y, U i)) (hic : ∀ i, IsIntegrallyClosed Γ(Y, U i))
    (hinj : ∀ i, Function.Injective (f.app (U i)))
    (hreg : ∀ i, ∀ a b : Γ(Y, U i), t i * a = (p : Γ(Y, U i)) * b →
      ∃ c, a = (p : Γ(Y, U i)) * c) {g : ℕ}
    (φ : letI := (f.app (U i0)).hom.toAlgebra
      integralClosure Γ(Y, U i0) Γ(A, f ⁻¹ᵁ U i0) →+* MvPolynomial (Fin g) (ZMod p))
    (hφ : Function.Surjective φ)
    (hker : letI := (f.app (U i0)).hom.toAlgebra
      RingHom.ker φ = Ideal.span {(p : integralClosure Γ(Y, U i0) Γ(A, f ⁻¹ᵁ U i0))}) :
    GeometricallyIntegral (pullback.snd (f.fromNormalization ≫ q)
      (Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p)))) := by
  have hc : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (PadicInt.toZMod : ℤ_[p] →+* ZMod p))) :=
    IsClosedImmersion.spec_of_surjective _ (ZMod.ringHom_surjective _)
  have hV : ∀ i, IsAffineOpen (f.fromNormalization ⁻¹ᵁ U i) :=
    fun i => (hU i).preimage f.fromNormalization
  have hs := fun i => special_app (f.fromNormalization ≫ q) (hV i)
  set c : Spec (.of (ZMod p)) ⟶ Spec (.of ℤ_[p]) :=
    Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) with hcdef
  let σ := pullback.fst (f.fromNormalization ≫ q) c
  have hW : ∀ i, IsAffineOpen (σ ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U i) := fun i => (hV i).preimage σ
  refine geometricallyIntegral_of_charts (pullback.snd (f.fromNormalization ≫ q) c)
    (σ ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U i0) ?_ (fun i => σ ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U i) hW
    (σ.iSup_preimage_eq_top (f.fromNormalization.iSup_preimage_eq_top hcov))
    (fun i => σ.app _ (f.fromNormalization.app _ (t i))) ?_ ?_
  · let := (f.app (U i0)).hom.toAlgebra
    let e : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U i0) ≃+*
        integralClosure Γ(Y, U i0) Γ(A, f ⁻¹ᵁ U i0) :=
      (f.normalizationObjIso (hU i0)).commRingCatIsoToRingEquiv
    obtain ⟨h1, h2⟩ := hs i0
    let a : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U i0) →+* MvPolynomial (Fin g) (ZMod p) :=
      φ.comp e.toRingHom
    have ha : Function.Surjective a := hφ.comp e.surjective
    have hk : RingHom.ker (σ.app (f.fromNormalization ⁻¹ᵁ U i0)).hom = RingHom.ker a := by
      ext b
      rw [RingHom.mem_ker, RingHom.mem_ker]
      refine (h2 b).trans ?_
      have h3 : a b = 0 ↔ e b ∈ RingHom.ker φ := Iff.rfl
      rw [h3, hker, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨d, hd⟩
        exact ⟨e d, by rw [hd, map_mul, map_natCast]⟩
      · rintro ⟨d, hd⟩
        exact ⟨e.symm d, e.injective (by rw [hd, map_mul, map_natCast, e.apply_symm_apply])⟩
    exact geometricallyIntegral_of_poly (hW i0)
      ((RingHom.quotientKerEquivOfSurjective h1).symm.trans
        ((Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective ha))) _
  · intro i b hb
    obtain ⟨b', rfl⟩ := (hs i).1 b
    have hb' : σ.app _ (f.fromNormalization.app _ (t i) * b') = 0 := by
      rw [map_mul]
      exact hb
    obtain ⟨d, hd⟩ := ((hs i).2 _).1 hb'
    refine ((hs i).2 b').2 ?_
    let := (f.app (U i)).hom.toAlgebra
    let e : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U i) ≃+*
        integralClosure Γ(Y, U i) Γ(A, f ⁻¹ᵁ U i) :=
      (f.normalizationObjIso (hU i)).commRingCatIsoToRingEquiv
    have he : e (f.fromNormalization.app (U i) (t i)) = algebraMap _ _ (t i) := by
      rw [Scheme.Hom.fromNormalization_app f (hU i)]
      exact e.apply_symm_apply _
    have h1 : Nontrivial Γ(A, f ⁻¹ᵁ U i) := (hinj i).nontrivial
    have h2 : Nonempty (f ⁻¹ᵁ U i) := by
      by_contra h3
      have h4 : f ⁻¹ᵁ U i = ⊥ := by
        rw [eq_bot_iff]
        exact fun x hx => h3 ⟨⟨x, hx⟩⟩
      rw [h4] at h1
      exact not_subsingleton Γ(A, ⊥) inferInstance
    have h3 : IsDomain Γ(A, f ⁻¹ᵁ U i) := inferInstance
    have hp : IsUnit (algebraMap Γ(Y, U i) Γ(A, f ⁻¹ᵁ U i) (p : Γ(Y, U i))) := by
      let ψ : ℚ_[p] →+* Γ(A, f ⁻¹ᵁ U i) :=
        (π.appLE ⊤ _ le_top).hom.comp (Scheme.ΓSpecIso (.of ℚ_[p])).inv.hom
      rw [map_natCast, ← map_natCast ψ]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map ψ
    have hdom' := hdom i
    have hic' := hic i
    obtain ⟨d', hd'⟩ := dvd_of_mul_eq (hinj i) (p : Γ(Y, U i)) (t i) hp (ht0 i) (hreg i)
      (e b') (e d) (by rw [← he, map_natCast, ← map_mul, hd, map_mul, map_natCast])
    exact ⟨e.symm d', e.injective (by
      rw [map_mul, e.apply_symm_apply, map_natCast, hd', map_natCast])⟩
  · intro i
    have h5 : σ ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ Y.basicOpen (t i) =
        Scheme.basicOpen _ (σ.app _ (f.fromNormalization.app _ (t i))) := by
      rw [Scheme.preimage_basicOpen, Scheme.preimage_basicOpen]
    exact h5.symm.le.trans (σ.preimage_mono (f.fromNormalization.preimage_mono
      ((ht i).symm.le.trans inf_le_left)))

end MO364658

section SecondPart

open OMA.S_mo_364658 AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace MO364658

open scoped nonZeroDivisors

lemma padic_isLocalizationAway (p : ℕ) [Fact p.Prime] :
    IsLocalization.Away (p : ℤ_[p]) ℚ_[p] := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · simpa using hp0
  · intro s
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖s‖ ≤ (p : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖s‖
        (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
      exact ⟨n, hn.le⟩
    have hpos : (0 : ℝ) < (p : ℝ) ^ n := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    refine ⟨n, ⟨s * (p : ℚ_[p]) ^ n, ?_⟩, ?_⟩
    · rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_mul_inv, div_le_one hpos]
      exact hn
    · rw [map_natCast]; rfl
  · intro a b hab
    exact ⟨0, by rw [PadicInt.ext hab]⟩

instance padic_generic_isOpenImmersion (p : ℕ) [Fact p.Prime] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))) :=
  have := padic_isLocalizationAway p
  IsOpenImmersion.of_isLocalization (p : ℤ_[p])

lemma isPullback_of_mono_factor {C : Type*} [Category C] {A P Y : C} (j : A ⟶ P) (g : P ⟶ Y)
    [Mono g] (f : A ⟶ Y) (h : j ≫ g = f) : IsPullback (𝟙 A) j f g := by
  refine IsPullback.of_isLimit' ⟨by simp [h]⟩ (PullbackCone.IsLimit.mk _ (fun s => s.fst) ?_ ?_ ?_)
  · intro s; simp
  · intro s
    rw [← cancel_mono g, Category.assoc, h, s.condition]
  · intro s m h1 h2
    simpa using h1

/-- Relative normalisation is unchanged over an open subscheme over which the map is integral. -/
theorem normalization_openImmersion {A Y S T : Scheme.{0}}
    (π : A ⟶ T) (q : Y ⟶ S) (g : T ⟶ S) [IsOpenImmersion g] (f : A ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (h : f ≫ q = π ≫ g)
    [hj0 : IsIntegralHom (pullback.lift f π h)] :
    ∃ e : pullback (f.fromNormalization ≫ q) g ≅ A,
      e.hom ≫ π = pullback.snd _ _ ∧ e.inv ≫ pullback.fst _ _ = f.toNormalization := by
  let g' := pullback.fst q g
  let j := pullback.lift f π h
  have hj : j ≫ g' = f := pullback.lift_fst _ _ _
  have hj2 : j ≫ pullback.snd q g = π := pullback.lift_snd _ _ _
  have hA : IsPullback (𝟙 A) j f g' := isPullback_of_mono_factor j g' f hj
  let e0 : A ≅ pullback f g' := hA.isoPullback
  have he0 : e0.hom ≫ pullback.fst f g' = 𝟙 A := hA.isoPullback_hom_fst
  have he0' : e0.hom ≫ pullback.snd f g' = j := hA.isoPullback_hom_snd
  have hint : IsIntegralHom (pullback.snd f g') := by
    have h1 : pullback.snd f g' = e0.inv ≫ j := by rw [← he0', Iso.inv_hom_id_assoc]
    have h2 : IsIntegralHom j := hj0
    rw [h1]
    infer_instance
  have hX : IsPullback (pullback.fst f.fromNormalization g')
      (pullback.snd f.fromNormalization g' ≫ pullback.snd q g)
      (f.fromNormalization ≫ q) g :=
    (IsPullback.of_hasPullback f.fromNormalization g').paste_vert
      (IsPullback.of_hasPullback q g)
  let i : A ≅ pullback (f.fromNormalization ≫ q) g :=
    e0 ≪≫ asIso (pullback.snd f g').toNormalization ≪≫ asIso (f.normalizationPullback g') ≪≫
      hX.isoPullback
  have hi1 : i.hom ≫ pullback.fst _ _ = f.toNormalization := by
    simp only [i, Iso.trans_hom, asIso_hom, Category.assoc, hX.isoPullback_hom_fst,
      Scheme.Hom.toNormalization_normalizationPullback_fst]
    rw [← Category.assoc, he0, Category.id_comp]
  have hi2 : i.hom ≫ pullback.snd _ _ = π := by
    simp only [i, Iso.trans_hom, asIso_hom, Category.assoc, hX.isoPullback_hom_snd,
      Scheme.Hom.normalizationPullback_snd_assoc,
      Scheme.Hom.toNormalization_fromNormalization_assoc]
    rw [← Category.assoc, he0', hj2]
  exact ⟨i.symm, by rw [← hi2]; simp, hi1⟩

theorem modelB_generic (p : ℕ) [Fact p.Prime] {A Y : Scheme.{0}}
    (π : A ⟶ Spec (.of ℚ_[p])) (q : Y ⟶ Spec (.of ℤ_[p])) (f : A ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (h : f ≫ q = π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])))
    [IsIntegralHom (pullback.lift f π h)] :
    ∃ e : pullback (f.fromNormalization ≫ q)
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))) ≅ A,
      e.hom ≫ π = pullback.snd _ _ ∧ e.inv ≫ pullback.fst _ _ = f.toNormalization := by
  exact normalization_openImmersion π q _ f h

lemma padicInt_injective_of_natCast_ne_zero (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B]
    [IsDomain B] (φ : ℤ_[p] →+* B) (hp : (p : B) ≠ 0) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  rw [PadicInt.unitCoeff_spec hx0, map_mul, map_pow, map_natCast] at hx
  rcases mul_eq_zero.mp hx with h | h
  · exact ((PadicInt.unitCoeff hx0).isUnit.map φ).ne_zero h
  · exact pow_ne_zero _ hp h

lemma padicInt_flat_of_natCast_ne_zero (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B]
    [IsDomain B] (φ : ℤ_[p] →+* B) (hp : (p : B) ≠ 0) : φ.Flat := by
  algebraize [φ]
  have hinj : Function.Injective (algebraMap ℤ_[p] B) :=
    padicInt_injective_of_natCast_ne_zero p φ hp
  have : FaithfulSMul ℤ_[p] B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Module.IsTorsionFree ℤ_[p] B := inferInstance
  exact (inferInstance : Module.Flat ℤ_[p] B)

lemma padicInt_flat_of_subsingleton (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B]
    [Subsingleton B] (φ : ℤ_[p] →+* B) : φ.Flat := by
  algebraize [φ]
  exact (inferInstance : Module.Flat ℤ_[p] B)

/-- An integral scheme over `ℤ_p` which receives a dominant map from a `ℚ_p`-scheme is flat. -/
lemma flat_of_dominant_padic (p : ℕ) [Fact p.Prime] {A X : Scheme.{0}} [IsIntegral X]
    (t : A ⟶ X) [IsDominant t] (π : A ⟶ Spec (.of ℚ_[p])) (a : X ⟶ Spec (.of ℤ_[p])) :
    Flat a := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat) (Q := RingHom.Flat)
    (fun V : X.affineOpens => V) (iSup_affineOpens_eq_top X) ?_
  intro V
  rw [← RingHom.Flat.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of ℤ_[p])).inv]
  rw [← CommRingCat.hom_comp]
  rcases isEmpty_or_nonempty (V : X.Opens) with hV | hV
  · have hbot : (V : X.Opens) = ⊥ := by
      ext x
      simp only [SetLike.mem_coe, TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false,
        iff_false]
      exact fun hx => hV.false ⟨x, hx⟩
    have : Subsingleton Γ(X, V) := by rw [hbot]; infer_instance
    exact padicInt_flat_of_subsingleton p _
  · refine padicInt_flat_of_natCast_ne_zero p _ ?_
    intro h0
    obtain ⟨x, hx⟩ := hV
    obtain ⟨y, hy⟩ := t.denseRange.exists_mem_open (V : X.Opens).2 ⟨x, hx⟩
    have hy' : y ∈ t ⁻¹ᵁ (V : X.Opens) := hy
    have : Nonempty (t ⁻¹ᵁ (V : X.Opens)) := ⟨⟨y, hy'⟩⟩
    have h1 : ((p : ℕ) : Γ(A, t ⁻¹ᵁ (V : X.Opens))) = 0 := by
      have := congrArg (t.app V.1).hom h0
      simpa using this
    let ψ : ℚ_[p] →+* Γ(A, t ⁻¹ᵁ (V : X.Opens)) :=
      ((Scheme.ΓSpecIso (.of ℚ_[p])).inv ≫ π.appLE ⊤ (t ⁻¹ᵁ (V : X.Opens)) le_top).hom
    have h2 : ψ (p : ℚ_[p]) = 0 := by rw [map_natCast]; exact h1
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ((map_eq_zero ψ).mp h2)

theorem modelB_flat (p : ℕ) [Fact p.Prime] {A Y : Scheme.{0}} [IsIntegral A]
    (π : A ⟶ Spec (.of ℚ_[p])) (q : Y ⟶ Spec (.of ℤ_[p])) (f : A ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] : Flat (f.fromNormalization ≫ q) :=
  flat_of_dominant_padic p f.toNormalization π _

lemma locallyOfFiniteType_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@LocallyOfFiniteType.{0}) :=
  (HasAffineProperty.iff.mp (HasRingHomProperty.HasAffineProperty
    (P := @LocallyOfFiniteType.{0}) (Q := RingHom.FiniteType))).1

lemma fromNormalization_isFinite {A Y : Scheme.{0}} (f : A ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] {ι : Type*} (U : ι → Y.affineOpens)
    (hU : ⨆ i, (U i : Y.Opens) = ⊤)
    (hfin : ∀ i, letI := (f.app (U i).1).hom.toAlgebra
      Module.Finite Γ(Y, (U i).1) (integralClosure Γ(Y, (U i).1) Γ(A, f ⁻¹ᵁ (U i).1))) :
    IsFinite f.fromNormalization := by
  rw [IsFinite.iff_isIntegralHom_and_locallyOfFiniteType]
  refine ⟨inferInstance, ?_⟩
  have hloc := locallyOfFiniteType_isZariskiLocalAtTarget
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @LocallyOfFiniteType.{0})
    (fun i => (U i).1) hU ?_
  intro i
  have : IsAffine (U i).1 := (U i).2
  have : IsAffine (f.fromNormalization ⁻¹ᵁ (U i).1) := (U i).2.preimage f.fromNormalization
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)]
  refine RingHom.Finite.finiteType ?_
  let := (f.app (U i).1).hom.toAlgebra
  have h1 : (f.fromNormalization.app (U i).1).hom.Finite := by
    rw [f.fromNormalization_app (U i).2, CommRingCat.hom_comp]
    refine RingHom.Finite.comp (RingHom.Finite.of_surjective _ ?_) ?_
    · exact (f.normalizationObjIso (U i).2).symm.commRingCatIsoToRingEquiv.surjective
    · exact RingHom.finite_algebraMap.mpr (hfin i)
  have key : ∀ W : Y.Opens, W = (U i).1 → (f.fromNormalization.app W).hom.Finite := by
    rintro _ rfl; exact h1
  rw [morphismRestrict_appTop]
  exact RingHom.Finite.comp
    (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (f.normalization.presheaf.map (eqToHom
        (image_morphismRestrict_preimage f.fromNormalization (U i).1 ⊤)).op)).2)
    (key ((U i).1.ι ''ᵁ ⊤) (by simp))

theorem modelB_proper (p : ℕ) [Fact p.Prime] {A Y : Scheme.{0}}
    (q : Y ⟶ Spec (.of ℤ_[p])) [IsProper q] (f : A ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] {ι : Type*} (U : ι → Y.affineOpens)
    (hU : ⨆ i, (U i : Y.Opens) = ⊤)
    (hfin : ∀ i, letI := (f.app (U i).1).hom.toAlgebra
      Module.Finite Γ(Y, (U i).1) (integralClosure Γ(Y, (U i).1) Γ(A, f ⁻¹ᵁ (U i).1))) :
    IsProper (f.fromNormalization ≫ q) := by
  have := fromNormalization_isFinite f U hU hfin
  infer_instance

lemma stalk_isIntegrallyClosed {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) [IsIntegrallyClosed Γ(X, U)] :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  exact isIntegrallyClosed_of_isLocalization (R := Γ(X, U)) (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)

theorem modelB_normal {A Y : Scheme.{0}} [IsIntegral A] (f : A ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] {ι : Type*} (U : ι → Y.affineOpens)
    (hU : ⨆ i, (U i : Y.Opens) = ⊤)
    (hn : ∀ i, IsIntegrallyClosed Γ(A, f ⁻¹ᵁ (U i).1)) : NormalModel f.normalization := by
  intro x
  refine ⟨inferInstance, ?_⟩
  have hx : f.fromNormalization x ∈ ⨆ i, (U i : Y.Opens) := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hi' : x ∈ f.fromNormalization ⁻¹ᵁ (U i).1 := hi
  obtain ⟨y, hy⟩ := f.toNormalization.denseRange.exists_mem_open
    (f.fromNormalization ⁻¹ᵁ (U i).1).2 ⟨x, hi'⟩
  have hy' : y ∈ f ⁻¹ᵁ (U i).1 := by
    have h1 : f.fromNormalization (f.toNormalization y) ∈ (U i).1 := hy
    rwa [← Scheme.Hom.comp_apply, f.toNormalization_fromNormalization] at h1
  have : Nonempty (f ⁻¹ᵁ (U i).1) := ⟨⟨y, hy'⟩⟩
  let := (f.app (U i).1).hom.toAlgebra
  have := hn i
  have : IsIntegrallyClosed (integralClosure Γ(Y, (U i).1) Γ(A, f ⁻¹ᵁ (U i).1)) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _ Γ(A, f ⁻¹ᵁ (U i).1)
  have : IsIntegrallyClosed Γ(f.normalization, f.fromNormalization ⁻¹ᵁ (U i).1) :=
    .of_equiv (f.normalizationObjIso (U i).2).symm.commRingCatIsoToRingEquiv
  exact stalk_isIntegrallyClosed ((U i).2.preimage f.fromNormalization) x hi'

lemma isIntegrallyClosed_of_subsingleton (R : Type*) [CommRing R] [Subsingleton R] :
    IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  have : Subsingleton (FractionRing R) := Module.subsingleton R _
  intro x _
  exact ⟨0, Subsingleton.elim _ _⟩

open TensorProduct in
lemma isIntegrallyClosedIn_tensor_of_smooth (P S F : Type) [CommRing P] [CommRing S] [CommRing F]
    [Algebra P S] [Algebra P F] [Algebra.Smooth P S] [IsIntegrallyClosedIn P F] :
    IsIntegrallyClosedIn S (S ⊗[P] F) := by
  have hPF : Function.Injective (algebraMap P F) :=
    (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn P F›).1
  have hflat : Module.Flat P S := inferInstance
  refine isIntegrallyClosedIn_iff.mpr
    ⟨Algebra.TensorProduct.includeLeft_injective (S := S) hPF, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := P) (S := S) (B := F)).2 ⟨x, hx⟩
  have hy' : ((TensorProduct.toIntegralClosure P S F y : integralClosure S (S ⊗[P] F)) :
      S ⊗[P] F) = x := congrArg Subtype.val hy
  rw [← hy']
  clear hy hy' hx
  induction y with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', by rw [map_add, map_add, ha', hb']; rfl⟩
  | tmul s c =>
    have hc : IsIntegral P (c : F) := c.2
    obtain ⟨a, ha⟩ := (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn P F›).2 hc
    refine ⟨a • s, ?_⟩
    change (a • s) ⊗ₜ[P] (1 : F) = s ⊗ₜ[P] (c : F)
    rw [← ha, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

open TensorProduct in
lemma isIntegrallyClosed_of_etale (P S : Type) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing S] [IsDomain S] [Algebra P S] [Algebra.Etale P S] : IsIntegrallyClosed S := by
  let F := FractionRing P
  have hflat : Module.Flat P S := inferInstance
  have htf : Module.IsTorsionFree P S := inferInstance
  have hPS : Function.Injective (algebraMap P S) := FaithfulSMul.algebraMap_injective P S
  have hin : IsIntegrallyClosedIn P F := (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mp ‹_›
  have h1 : IsIntegrallyClosedIn S (S ⊗[P] F) := isIntegrallyClosedIn_tensor_of_smooth P S F
  have hM : Algebra.algebraMapSubmonoid S P⁰ ≤ S⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ hPS).mpr (nonZeroDivisors.ne_zero ha))
  have hdom : IsDomain (S ⊗[P] F) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Algebra.algebraMapSubmonoid S P⁰) _ hM
  have hdom' : IsDomain (F ⊗[P] S) :=
    (Algebra.TensorProduct.comm P F S).toMulEquiv.isDomain _
  have hfin : Module.Finite F (F ⊗[P] S) := Algebra.FormallyUnramified.finite_of_free F _
  have hfield' : IsField (F ⊗[P] S) :=
    isField_of_isIntegral_of_isField' (R := F) (Field.toIsField F)
  have hfield : IsField (S ⊗[P] F) :=
    (Algebra.TensorProduct.comm P S F).toMulEquiv.isField hfield'
  have : IsIntegrallyClosed (S ⊗[P] F) := hfield.toField.instIsIntegrallyClosed
  have : FaithfulSMul S (S ⊗[P] F) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (isIntegrallyClosedIn_iff.mp h1).1
  exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn S (S ⊗[P] F)

/-- A smooth domain over a field is integrally closed, locally at each prime. -/
lemma exists_away_isIntegrallyClosed (K S : Type) [Field K] [CommRing S] [IsDomain S]
    [Algebra K S] [Algebra.Smooth K S] (m : Ideal S) [m.IsPrime] :
    ∃ f ∉ m, IsIntegrallyClosed (Localization.Away f) := by
  obtain ⟨f, hfm, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := m)
  have hf0 : f ≠ 0 := fun h => hfm (h ▸ m.zero_mem)
  have : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  exact ⟨f, hfm, isIntegrallyClosed_of_etale (MvPolynomial (Fin n) K) (Localization.Away f)⟩

theorem stalk_normal_of_smooth {K : Type} [Field K] {A : Scheme.{0}} [IsIntegral A]
    (a : A ⟶ Spec (.of K)) [Smooth a] (x : A) : IsIntegrallyClosed (A.presheaf.stalk x) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := A.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have hxW' : x ∈ W := hxW
  have hne : Nonempty W := ⟨⟨x, hxW'⟩⟩
  let φ : K →+* Γ(A, W) := (a.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  have hsm : φ.Smooth :=
    (RingHom.Smooth.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of K)).inv
      (a.appLE ⊤ W le_top)).mpr (a.smooth_appLE (isAffineOpen_top _) hW le_top)
  algebraize [φ]
  have hsm' : Algebra.Smooth K Γ(A, W) := hsm
  let := A.presheaf.algebra_section_stalk ⟨x, hxW'⟩
  have hloc := hW.isLocalization_stalk ⟨x, hxW'⟩
  obtain ⟨f, hf, hcl⟩ := exists_away_isIntegrallyClosed K Γ(A, W)
    (hW.primeIdealOf ⟨x, hxW'⟩).asIdeal
  have hxf : x ∈ A.basicOpen f := by
    rw [A.mem_basicOpen f x hxW']
    exact IsLocalization.map_units (A.presheaf.stalk x)
      (⟨f, hf⟩ : (hW.primeIdealOf ⟨x, hxW'⟩).asIdeal.primeCompl)
  have := hW.isLocalization_basicOpen f
  have : IsIntegrallyClosed Γ(A, A.basicOpen f) :=
    .of_equiv (IsLocalization.algEquiv (.powers f) (Localization.Away f)
      Γ(A, A.basicOpen f)).toRingEquiv
  exact stalk_isIntegrallyClosed (hW.basicOpen f) x hxf

lemma isIntegrallyClosed_of_stalks {X : Scheme.{0}} [IsIntegral X] {W : X.Opens}
    (hW : IsAffineOpen W) [Nonempty W] (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIntegrallyClosed Γ(X, W) := by
  refine IsIntegrallyClosed.of_localization_maximal fun P _ hP => ?_
  let y : PrimeSpectrum Γ(X, W) := ⟨P, hP.isPrime⟩
  have hy : hW.fromSpec y ∈ W := (hW.isoSpec.inv _).2
  let : Algebra Γ(X, W) (X.presheaf.stalk (hW.fromSpec y)) :=
    X.presheaf.algebra_section_stalk ⟨hW.fromSpec y, hy⟩
  have hl : IsLocalization P.primeCompl (X.presheaf.stalk (hW.fromSpec y)) :=
    hW.isLocalization_stalk' y hy
  have := h (hW.fromSpec y)
  exact .of_equiv (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk (hW.fromSpec y))
    (Localization.AtPrime P)).toRingEquiv

theorem normal_of_smooth {K : Type} [Field K] {A : Scheme.{0}} [IsIntegral A]
    (a : A ⟶ Spec (.of K)) [Smooth a] {W : A.Opens} (hW : IsAffineOpen W) :
    IsIntegrallyClosed Γ(A, W) := by
  rcases isEmpty_or_nonempty W with hV | hV
  · have hbot : W = ⊥ := by
      ext x
      simp only [SetLike.mem_coe, TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false,
        iff_false]
      exact fun hx => hV.false ⟨x, hx⟩
    have : Subsingleton Γ(A, W) := by rw [hbot]; infer_instance
    exact isIntegrallyClosed_of_subsingleton _
  · exact isIntegrallyClosed_of_stalks hW (stalk_normal_of_smooth a)

theorem normalModel_of_smooth {K : Type} [Field K] {A : Scheme.{0}} [IsIntegral A]
    (a : A ⟶ Spec (.of K)) [Smooth a] : NormalModel A :=
  fun x => ⟨inferInstance, stalk_normal_of_smooth a x⟩

/-- The combination of `modelB_normal` and `normal_of_smooth`. -/
theorem modelB_normal_of_smooth {K : Type} [Field K] {A Y : Scheme.{0}} [IsIntegral A]
    (a : A ⟶ Spec (.of K)) [Smooth a] (f : A ⟶ Y) [IsAffineHom f] :
    NormalModel f.normalization :=
  modelB_normal f (fun U : Y.affineOpens => U) (iSup_affineOpens_eq_top Y)
    (fun U => normal_of_smooth a (U.2.preimage f))

end MO364658
end SecondPart


namespace MO364658

section SchemePart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-! ## Job 1: the chart of the special fibre and the section -/

/-- Two ring homs from `ℤ_[p]` to a ring killed by `p` agree. -/
theorem padicInt_hom_ext {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [Algebra (ZMod p) T]
    (a b : ℤ_[p] →+* T) : a = b := by
  have key : ∀ c : ℤ_[p] →+* T, ∃ c' : ZMod p →+* T, c = c'.comp PadicInt.toZMod := by
    intro c
    have hs : Function.Surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) :=
      ZMod.ringHom_surjective _
    have hk : RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) ≤ RingHom.ker c := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem,
        RingHom.mem_ker, map_natCast, ← map_natCast (algebraMap (ZMod p) T), ZMod.natCast_self,
        map_zero]
    exact ⟨RingHom.liftOfSurjective _ hs ⟨c, hk⟩, (RingHom.liftOfSurjective_comp _ hs ⟨c, hk⟩).symm⟩
  obtain ⟨a', rfl⟩ := key a
  obtain ⟨b', rfl⟩ := key b
  rw [Subsingleton.elim a' b']

/-- `P = Γ / p` is the pushout of `Γ` along the residue map of `ℤ_[p]`. -/
theorem isPushout_of_ker {p : ℕ} [Fact p.Prime] {G P : Type} [CommRing G] [CommRing P]
    (ψ : ℤ_[p] →+* G) (ι : ZMod p →+* P) (φ : G →+* P) (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {(p : G)}) :
    IsPushout (CommRingCat.ofHom ψ) (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p))
      (CommRingCat.ofHom φ) (CommRingCat.ofHom ι) := by
  let := ι.toAlgebra
  have w : φ.comp ψ = ι.comp PadicInt.toZMod := padicInt_hom_ext _ _
  refine ⟨⟨by rw [← CommRingCat.ofHom_comp, w, CommRingCat.ofHom_comp]⟩,
    ⟨PushoutCocone.IsColimit.mk _ (fun s => CommRingCat.ofHom
      (RingHom.liftOfSurjective φ hφ ⟨s.inl.hom, ?_⟩)) ?_ ?_ ?_⟩⟩
  · let := (s.inr.hom).toAlgebra
    rw [hker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast,
      ← map_natCast s.inr.hom, ← map_zero s.inr.hom]
    congr 1
    exact ZMod.natCast_self p
  · intro s
    ext x
    exact RingHom.liftOfSurjective_comp_apply φ hφ ⟨s.inl.hom, _⟩ x
  · intro s
    ext x
    exact RingHom.congr_fun (Subsingleton.elim
      ((RingHom.liftOfSurjective φ hφ ⟨s.inl.hom, _⟩).comp ι : ZMod p →+* s.pt) s.inr.hom) x
  · intro s m h1 h2
    ext x
    obtain ⟨y, rfl⟩ := hφ x
    have e1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom h1) y
    exact e1.trans (RingHom.liftOfSurjective_comp_apply φ hφ ⟨s.inl.hom, _⟩ y).symm

/-- The chart of the special fibre over an affine open `V` with `Γ(X, V) / p = P` is `Spec P`. -/
theorem chart_iso {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} (F : X ⟶ Spec (.of ℤ_[p]))
    {V : X.Opens} (hV : IsAffineOpen V) {P : Type} [CommRing P] (ι : ZMod p →+* P)
    (φ : Γ(X, V) →+* P) (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {(p : Γ(X, V))}) :
    ∃ e : ((pullback.fst F (Spec.map (CommRingCat.ofHom
        (PadicInt.toZMod : ℤ_[p] →+* ZMod p)))) ⁻¹ᵁ V : Scheme.{0}) ≅ Spec (.of P),
      Scheme.Opens.ι _ ≫ pullback.snd F (Spec.map (CommRingCat.ofHom
        (PadicInt.toZMod : ℤ_[p] →+* ZMod p))) = e.hom ≫ Spec.map (CommRingCat.ofHom ι) := by
  set cl := Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) with hcl
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℤ_[p] →+* Γ(X, V),
      hV.fromSpec ≫ F = Spec.map (CommRingCat.ofHom ψ) := by
    refine ⟨(Spec.preimage (hV.fromSpec ≫ F)).hom, ?_⟩
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have h1 : IsPullback (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom ι))
      (hV.fromSpec ≫ F) cl := by
    rw [hψ]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_of_ker ψ ι φ hφ hker)
  let i : Spec (.of P) ⟶ pullback F cl :=
    pullback.lift (Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec) (Spec.map (CommRingCat.ofHom ι))
      (by rw [Category.assoc]; exact h1.w)
  have hi1 : i ≫ pullback.fst F cl = Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec :=
    pullback.lift_fst _ _ _
  have hi2 : i ≫ pullback.snd F cl = Spec.map (CommRingCat.ofHom ι) := pullback.lift_snd _ _ _
  have h2 : IsPullback i (Spec.map (CommRingCat.ofHom φ)) (pullback.fst F cl) hV.fromSpec := by
    refine IsPullback.of_right (h₁₂ := pullback.snd F cl) (h₂₂ := F) (v₁₃ := cl) ?_ hi1
      (IsPullback.of_hasPullback F cl).flip
    rw [hi2]
    exact h1.flip
  have : IsOpenImmersion i :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h2.flip inferInstance
  have hr : Set.range i = Set.range (Scheme.Opens.ι ((pullback.fst F cl) ⁻¹ᵁ V)) := by
    rw [Scheme.Opens.range_ι]
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      change (pullback.fst F cl) (i w) ∈ (V : Set X)
      rw [← Scheme.Hom.comp_apply, hi1, Scheme.Hom.comp_apply, ← hV.range_fromSpec]
      exact ⟨_, rfl⟩
    · intro hz
      have hz' : (pullback.fst F cl) z ∈ (V : Set X) := hz
      rw [← hV.range_fromSpec] at hz'
      obtain ⟨y, hy⟩ := hz'
      obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback h2 z y hy.symm
      exact ⟨w, hw⟩
  refine ⟨(IsOpenImmersion.isoOfRangeEq _ _ hr).symm, ?_⟩
  rw [← hi2, Iso.symm_hom, IsOpenImmersion.isoOfRangeEq_inv_fac_assoc]

theorem smooth_SpecMap_C (k : Type) [CommRing k] (g : ℕ) :
    Smooth (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin g) k))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    ← MvPolynomial.algebraMap_eq, RingHom.smooth_algebraMap]
  exact { }

open AffineSpace in
theorem geometricallyIntegral_SpecMap_C (k : Type) [CommRing k] (g : ℕ) :
    GeometricallyIntegral
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin g) k))) := by
  have h3 : GeometricallyIntegral ((AffineSpace.SpecIso (Fin g) (.of k)).inv ≫
      𝔸(Fin g; Spec (.of k)) ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩) inferInstance
  rw [AffineSpace.SpecIso_inv_over] at h3
  exact h3

/-- The chart of the special fibre over `V` is an affine space, hence geometrically integral. -/
theorem geomIntegral_chart {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} (F : X ⟶ Spec (.of ℤ_[p]))
    {V : X.Opens} (hV : IsAffineOpen V) {g : ℕ} (φ : Γ(X, V) →+* MvPolynomial (Fin g) (ZMod p))
    (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {(p : Γ(X, V))}) :
    let closed := Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p))
    let U : (pullback F closed).Opens := (pullback.fst F closed) ⁻¹ᵁ V
    Smooth (U.ι ≫ pullback.snd F closed) ∧ GeometricallyIntegral (U.ι ≫ pullback.snd F closed) := by
  intro closed U
  obtain ⟨e, he⟩ := chart_iso F hV MvPolynomial.C φ hφ hker
  have h1 := smooth_SpecMap_C (ZMod p) g
  have h2 := geometricallyIntegral_SpecMap_C (ZMod p) g
  rw [he]
  exact ⟨MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩) h1,
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩) h2⟩

/-- The section and its smooth neighbourhood in the special fibre. -/
theorem modelB_section {p : ℕ} [Fact p.Prime] {X A : Scheme.{0}} (F : X ⟶ Spec (.of ℤ_[p]))
    (τ : A ⟶ X) (η : Spec (.of ℚ_[p]) ⟶ A)
    {V : X.Opens} (hV : IsAffineOpen V) (σ : Γ(X, V) →+* ℤ_[p]) {g : ℕ}
    (φ : Γ(X, V) →+* MvPolynomial (Fin g) (ZMod p))
    (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {(p : Γ(X, V))}) :
    let generic := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))
    let closed := Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p))
    generic ≫ (Spec.map (CommRingCat.ofHom σ) ≫ hV.fromSpec) = η ≫ τ →
    (Spec.map (CommRingCat.ofHom σ) ≫ hV.fromSpec) ≫ F = 𝟙 _ →
    ∃ s : Spec (.of ℤ_[p]) ⟶ X, s ≫ F = 𝟙 _ ∧ η ≫ τ = generic ≫ s ∧
      ∃ t : Spec (.of (ZMod p)) ⟶ pullback F closed,
        t ≫ pullback.fst F closed = closed ≫ s ∧ t ≫ pullback.snd F closed = 𝟙 _ ∧
        ∃ U : (pullback F closed).Opens, (∀ z, t z ∈ U) ∧
          Smooth (U.ι ≫ pullback.snd F closed) := by
  intro generic closed h1 h2
  have w : (closed ≫ Spec.map (CommRingCat.ofHom σ) ≫ hV.fromSpec) ≫ F = 𝟙 _ ≫ closed := by
    rw [Category.assoc, h2, Category.comp_id, Category.id_comp]
  refine ⟨Spec.map (CommRingCat.ofHom σ) ≫ hV.fromSpec, h2, h1.symm,
    pullback.lift _ _ w, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
    (pullback.fst F closed) ⁻¹ᵁ V, fun z => ?_, (geomIntegral_chart F hV φ hφ hker).1⟩
  change (pullback.fst F closed) ((pullback.lift _ _ w) z) ∈ (V : Set X)
  rw [← Scheme.Hom.comp_apply, pullback.lift_fst, ← Category.assoc, Scheme.Hom.comp_apply,
    ← hV.range_fromSpec]
  exact ⟨_, rfl⟩

end SchemePart

/-! ## Job 2: the tube -/

open scoped Polynomial

/-- If `B / p` is reduced, then `B` is integrally closed in `B[1/p]`. -/
theorem mem_of_integral {R T : Type*} [CommRing R] [CommRing T] [IsReduced T] (B : Subring R)
    (Φ : B →+* T) (p : ℕ) (hp : IsUnit (p : R)) (hker : RingHom.ker Φ = Ideal.span {(p : B)})
    (r : ℕ) : ∀ e : R, (p : R) ^ r * e ∈ B → B.subtype.IsIntegralElem e → e ∈ B := by
  induction r with
  | zero => intro e h _; simpa using h
  | succ r ih =>
    intro e h hi
    have hpi : B.subtype.IsIntegralElem (p : R) := by
      have := B.subtype.isIntegralElem_map (x := (p : B))
      rwa [map_natCast] at this
    have h1 : (p : R) * e ∈ B :=
      ih _ (by rw [← mul_assoc, ← pow_succ]; exact h) (RingHom.IsIntegralElem.mul _ hpi hi)
    obtain ⟨f, hf, hfe⟩ := hi
    have h2 : (f.scaleRoots (p : B)).eval ⟨(p : R) * e, h1⟩ = 0 := by
      have h3 : Polynomial.eval₂ B.subtype (B.subtype ⟨(p : R) * e, h1⟩)
          (f.scaleRoots (p : B)) = 0 := by
        have h4 := Polynomial.scaleRoots_eval₂_eq_zero B.subtype (s := (p : B)) hfe
        rw [map_natCast] at h4
        exact h4
      rw [Polynomial.eval₂_at_apply] at h3
      exact B.subtype_injective (h3.trans (map_zero _).symm)
    have h7 : Φ ⟨(p : R) * e, h1⟩ = 0 := by
      rcases subsingleton_or_nontrivial T with hT | hT
      · exact Subsingleton.elim _ _
      · have hΦp : Φ (p : B) = 0 := by
          rw [← RingHom.mem_ker, hker]
          exact Ideal.mem_span_singleton_self _
        have h5 : (f.scaleRoots (p : B)).map Φ = Polynomial.X ^ (f.map Φ).natDegree := by
          rw [Polynomial.map_scaleRoots _ _ _
            (by rw [hf.leadingCoeff, map_one]; exact one_ne_zero), hΦp,
            Polynomial.scaleRoots_zero, (hf.map Φ).leadingCoeff, one_smul]
        have h6 := congrArg Φ h2
        rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, h5,
          Polynomial.eval_pow, Polynomial.eval_X] at h6
        exact IsReduced.eq_zero _ ⟨_, h6⟩
    have h8 : (⟨(p : R) * e, h1⟩ : B) ∈ Ideal.span {(p : B)} := by
      rw [← hker, RingHom.mem_ker]
      exact h7
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h8
    have h9 := congrArg B.subtype hy
    rw [map_mul, map_natCast] at h9
    have h10 : (p : R) * e = (p : R) * B.subtype y := by
      rw [mul_comm (p : R) (B.subtype y)]
      exact h9.symm
    rw [hp.mul_left_cancel h10]
    exact y.2

theorem integral_through {Q R : Type*} [CommRing Q] [CommRing R] (τ : Q →+* R) (B : Subring R)
    (h : ∀ q, τ q ∈ B) {x : R} (hx : τ.IsIntegralElem x) : B.subtype.IsIntegralElem x := by
  obtain ⟨f, hf, hfx⟩ := hx
  have h1 : B.subtype.comp (τ.codRestrict B h) = τ := RingHom.ext fun _ => rfl
  exact ⟨f.map (τ.codRestrict B h), hf.map _, by rw [Polynomial.eval₂_map, h1, hfx]⟩


end MO364658

open OMA.S_mo_364658 AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace MO364658

section
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev generic (p : ℕ) [Fact p.Prime] :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))

noncomputable abbrev closed (p : ℕ) [Fact p.Prime] :=
  Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p))

def HasModel {A : Scheme.{0}} (π : A ⟶ Spec (.of ℚ_[p])) (o : Spec (.of ℚ_[p]) ⟶ A) : Prop :=
  ∃ (X : Scheme) (F : X ⟶ Spec (.of ℤ_[p])), NormalModel X ∧
    IsProper F ∧ Flat F ∧ GeometricallyIntegral (pullback.snd F (closed p)) ∧
    ∃ (e : pullback F (generic p) ≅ A) (s : Spec (.of ℤ_[p]) ⟶ X),
      e.hom ≫ π = pullback.snd F (generic p) ∧ s ≫ F = 𝟙 _ ∧
      o ≫ e.inv ≫ pullback.fst F (generic p) = generic p ≫ s ∧
      ∃ (t : Spec (.of (ZMod p)) ⟶ pullback F (closed p)),
        t ≫ pullback.fst F (closed p) = closed p ≫ s ∧ t ≫ pullback.snd F (closed p) = 𝟙 _ ∧
        ∃ U : (pullback F (closed p)).Opens, (∀ z, t z ∈ U) ∧
          Smooth (U.ι ≫ pullback.snd F (closed p))

theorem extend_point {X Y : Scheme.{0}} (F : X ⟶ Y) [UniversallyClosed F]
    (a : Spec (.of ℚ_[p]) ⟶ X) (b : Spec (.of ℤ_[p]) ⟶ Y) (w : a ≫ F = generic p ≫ b) :
    ∃ s : Spec (.of ℤ_[p]) ⟶ X, generic p ≫ s = a ∧ s ≫ F = b := by
  have h : UniversallyClosed F := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  let S : ValuativeCommSq F := ⟨ℤ_[p], ℚ_[p], a, b, ⟨w⟩⟩
  have hl : S.commSq.HasLift := h.1 S
  exact ⟨S.commSq.lift, S.commSq.fac_left, S.commSq.fac_right⟩

theorem generic_range {Y : Scheme.{0}} (q : Y ⟶ Spec (.of ℤ_[p])) (U : Y.Opens) :
    (pullback.fst q (generic p)).opensRange ⊓ U = Y.basicOpen (p : Γ(Y, U)) := by
  have := padic_isLocalizationAway p
  have h : (generic p).opensRange = (Spec (.of ℤ_[p])).basicOpen
      ((Scheme.ΓSpecIso (.of ℤ_[p])).inv (p : ℤ_[p])) := by
    rw [basicOpen_eq_of_affine]
    exact TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range ℚ_[p] (p : ℤ_[p]))
  rw [Scheme.Hom.opensRange_pullbackFst, h, inf_comm, ← Scheme.basicOpen_appLE q U ⊤ le_top]
  simp only [map_natCast]

theorem clear_on_open {Z Y : Scheme.{0}} (j : Z ⟶ Y) [IsOpenImmersion j] {U : Y.Opens}
    (hU : IsAffineOpen U) (t : Γ(Y,U)) (he : j.opensRange ⊓ U = Y.basicOpen t)
    (b : Γ(Z,j ⁻¹ᵁ U)) : ∃ n : ℕ, ∃ a : Γ(Y,U), b * j.app U t ^ n = j.app U a := by
  let e := IsOpenImmersion.ΓIso j U
  let ρ := Y.presheaf.map (homOfLE (inf_le_right : j.opensRange ⊓ U ≤ U)).op
  let := ρ.hom.toAlgebra
  have := hU.isLocalization_of_eq_basicOpen t (homOfLE inf_le_right) he
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj t (e.hom b)
  refine ⟨n, a, e.commRingCatIsoToRingEquiv.injective ?_⟩
  change e.hom _ = e.hom _
  rw [map_mul, map_pow, IsOpenImmersion.app_ΓIso_hom_apply, IsOpenImmersion.app_ΓIso_hom_apply]
  exact h

theorem finite_after_clearing {P B R : Type} [CommRing P] [CommRing B] [CommRing R]
    (i : P →+* B) (j : B →+* R) (hj : j.Finite) (w : P)
    (hw : ∀ b : B, ∃ n : ℕ, ∃ a : P, b * i w ^ n = i a) :
    letI := (j.comp i).toAlgebra
    ∃ s : Finset R, ∀ r : R, ∃ n : ℕ, w ^ n • r ∈ Submodule.span P (s : Set R) := by
  let := (j.comp i).toAlgebra
  let := j.toAlgebra
  have : Module.Finite B R := hj
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := R)
  let M := Submodule.span P (s : Set R)
  refine ⟨s, fun r => ?_⟩
  have hr : r ∈ Submodule.span B (s : Set R) := by rw [hs]; trivial
  induction hr using Submodule.span_induction with
  | mem x hx => exact ⟨0, by simpa using (Submodule.subset_span (R := P) hx)⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m+n, ?_⟩
    rw [smul_add, pow_add, mul_comm (w^m), mul_smul, mul_comm (w^n), mul_smul]
    exact M.add_mem (M.smul_mem _ hm) (M.smul_mem _ hn)
  | smul b x _ hx =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n,a,ha⟩ := hw b
    refine ⟨n+m, ?_⟩
    have he : w ^ (n+m) • (b • x) = a • (w ^ m • x) := by
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        pow_add, map_mul, map_pow, ← ha]
      ring
    rw [he]
    exact M.smul_mem _ hm
end
end MO364658

namespace MO364658
section
variable {p : ℕ} [Fact p.Prime] {A Y : Scheme.{0}}

theorem generic_finite (π : A ⟶ Spec (.of ℚ_[p])) [IsProper π] (q : Y ⟶ Spec (.of ℤ_[p]))
    [IsSeparated q] (f : A ⟶ Y) [IsAffineHom f] (h : f ≫ q = π ≫ generic p) :
    IsFinite (pullback.lift f π h) := by
  let j := pullback.lift f π h
  let g := pullback.fst q (generic p)
  have hj : j ≫ g = f := pullback.lift_fst _ _ _
  have h1 : IsAffineHom j :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (isPullback_of_mono_factor j g f hj) inferInstance
  have h2 : IsProper (j ≫ pullback.snd q (generic p)) := by
    rw [show j ≫ pullback.snd q (generic p) = π from pullback.lift_snd _ _ _]
    infer_instance
  exact IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp j (pullback.snd q (generic p)), h1⟩

theorem finite_on_chart_aux {Z : Scheme.{0}} (g : Z ⟶ Y) [IsOpenImmersion g] [IsAffineHom g]
    (j : A ⟶ Z) [IsFinite j] {U : Y.Opens} (hU : IsAffineOpen U)
    (t : Γ(Y,U)) (he : g.opensRange ⊓ U = Y.basicOpen t) :
    letI := ((j ≫ g).app U).hom.toAlgebra
    ∃ s : Finset Γ(A,(j ≫ g) ⁻¹ᵁ U), ∀ r : Γ(A,(j ≫ g) ⁻¹ᵁ U),
      ∃ n : ℕ, t ^ n • r ∈ Submodule.span Γ(Y,U) (s : Set Γ(A,(j ≫ g) ⁻¹ᵁ U)) :=
  finite_after_clearing (g.app U).hom (j.app (g ⁻¹ᵁ U)).hom
    (j.finite_app _ (hU.preimage g)) t (clear_on_open g hU t he)

theorem finite_on_chart (π : A ⟶ Spec (.of ℚ_[p])) [IsProper π] [IsIntegral A]
    (q : Y ⟶ Spec (.of ℤ_[p])) [IsProper q] (f : A ⟶ Y) [IsAffineHom f]
    (h : f ≫ q = π ≫ generic p) {U : Y.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(Y,U)] [IsIntegrallyClosed Γ(Y,U)] (hi : Function.Injective (f.app U)) :
    letI := (f.app U).hom.toAlgebra
    Module.Finite Γ(Y,U) (integralClosure Γ(Y,U) Γ(A,f ⁻¹ᵁ U)) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have : IsNoetherianRing Γ(Y,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have : Nontrivial Γ(A,f ⁻¹ᵁ U) := hi.nontrivial
  have : Nonempty (f ⁻¹ᵁ U) := by
    by_contra h3
    have h4 : f ⁻¹ᵁ U = ⊥ := by
      rw [eq_bot_iff]
      exact fun x hx => h3 ⟨⟨x, hx⟩⟩
    have h5 : Subsingleton Γ(A,f ⁻¹ᵁ U) := by rw [h4]; infer_instance
    exact not_subsingleton Γ(A,f ⁻¹ᵁ U) h5
  let ψ : ℚ_[p] →+* Γ(A, f ⁻¹ᵁ U) :=
    (π.appLE ⊤ _ le_top).hom.comp (Scheme.ΓSpecIso (.of ℚ_[p])).inv.hom
  have hc : CharZero Γ(A, f ⁻¹ᵁ U) := ⟨fun m n hmn => Nat.cast_injective (R := ℚ_[p])
    (ψ.injective (by simpa only [map_natCast] using hmn))⟩
  have hc' : CharZero Γ(Y,U) := ⟨fun m n hmn => Nat.cast_injective (R := Γ(A, f ⁻¹ᵁ U))
    (by simpa only [map_natCast] using congrArg (f.app U).hom hmn)⟩
  let g := pullback.fst q (generic p)
  have hg : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback q (generic p)).flip inferInstance
  let j := pullback.lift f π h
  have hj : IsFinite j := generic_finite π q f h
  have e : f = j ≫ g := (pullback.lift_fst _ _ _).symm
  have hgen : letI := (f.app U).hom.toAlgebra
      ∃ s : Finset Γ(A,f ⁻¹ᵁ U), ∀ r : Γ(A,f ⁻¹ᵁ U),
        ∃ n : ℕ, (p : Γ(Y,U)) ^ n • r ∈ Submodule.span Γ(Y,U) (s : Set Γ(A,f ⁻¹ᵁ U)) := by
    rw [e]
    exact finite_on_chart_aux g j hU _ (generic_range q U)
  let := (f.app U).hom.toAlgebra
  obtain ⟨s, hs⟩ := hgen
  exact finite_integralClosure hi (p : Γ(Y,U))
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) s hs

end
end MO364658

namespace MO364658

theorem ker_precomp_equiv {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (p : ℕ) (φ : S →+* T) (e : R ≃+* S) (hk : RingHom.ker φ = Ideal.span {(p : S)}) :
    RingHom.ker (φ.comp e.toRingHom) = Ideal.span {(p : R)} := by
  ext x
  change e x ∈ RingHom.ker φ ↔ _
  rw [hk, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨e.symm y, e.injective (by rw [map_mul, map_natCast, e.apply_symm_apply, hy])⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e y, by rw [map_mul, map_natCast]⟩

variable {p : ℕ} [Fact p.Prime] {A : Scheme.{0}} (π : A ⟶ Spec (.of ℚ_[p]))
    (o : Spec (.of ℚ_[p]) ⟶ A)

/-- Data for a finite projection on the generic fibre, with one distinguished chart. -/
structure Projection where
  Y : Scheme.{0}
  q : Y ⟶ Spec (.of ℤ_[p])
  proper : IsProper q
  f : A ⟶ Y
  affine : IsAffineHom f
  overBase : f ≫ q = π ≫ generic p
  Index : Type
  U : Index → Y.Opens
  aff : ∀ i, IsAffineOpen (U i)
  cover : ⨆ i, U i = ⊤
  i₀ : Index
  t : ∀ i, Γ(Y,U i)
  t_ne : ∀ i, t i ≠ 0
  overlap : ∀ i, U i₀ ⊓ U i = Y.basicOpen (t i)
  domain : ∀ i, IsDomain Γ(Y,U i)
  normal : ∀ i, IsIntegrallyClosed Γ(Y,U i)
  injective : ∀ i, Function.Injective (f.app (U i))
  regular : ∀ i, ∀ a b : Γ(Y,U i), t i * a = (p : Γ(Y,U i)) * b →
    ∃ c, a = (p : Γ(Y,U i)) * c
  b : Spec (.of ℤ_[p]) ⟶ Y
  section_base : b ≫ q = 𝟙 _
  centre : o ≫ f = generic p ≫ b
  inside : ∀ z, b z ∈ U i₀
  chart : letI := (f.app (U i₀)).hom.toAlgebra
    ∃ (d : ℕ) (φ : integralClosure Γ(Y,U i₀) Γ(A,f ⁻¹ᵁ U i₀) →+* MvPolynomial (Fin d) (ZMod p)),
      Function.Surjective φ ∧ RingHom.ker φ =
        Ideal.span {(p : integralClosure Γ(Y,U i₀) Γ(A,f ⁻¹ᵁ U i₀))}

variable {π o}

theorem Projection.properModel [IsIntegral A] [IsProper π] (P : Projection π o) :
    letI := P.affine
    IsProper (P.f.fromNormalization ≫ P.q) := by
  have := P.affine
  have := P.proper
  refine modelB_proper p P.q P.f (fun i => ⟨P.U i, P.aff i⟩) P.cover ?_
  intro i
  have := P.domain i
  have := P.normal i
  exact finite_on_chart π P.q P.f P.overBase (P.aff i) (P.injective i)

theorem Projection.special [IsIntegral A] (P : Projection π o) :
    letI := P.affine
    GeometricallyIntegral (pullback.snd (P.f.fromNormalization ≫ P.q) (closed p)) := by
  have := P.affine
  obtain ⟨d, φ, hs, hk⟩ := P.chart
  exact modelB_special π P.q P.f P.U P.aff P.cover P.i₀ P.t P.t_ne P.overlap
    P.domain P.normal P.injective P.regular φ hs hk

theorem Projection.sectionAndOpen (P : Projection π o) :
    letI := P.affine
    let F := P.f.fromNormalization ≫ P.q
    ∃ s : Spec (.of ℤ_[p]) ⟶ P.f.normalization, s ≫ F = 𝟙 _ ∧
      o ≫ P.f.toNormalization = generic p ≫ s ∧
      ∃ t : Spec (.of (ZMod p)) ⟶ pullback F (closed p),
        t ≫ pullback.fst F (closed p) = closed p ≫ s ∧ t ≫ pullback.snd F (closed p) = 𝟙 _ ∧
        ∃ U : (pullback F (closed p)).Opens, (∀ z, t z ∈ U) ∧
          Smooth (U.ι ≫ pullback.snd F (closed p)) := by
  have := P.affine
  let F := P.f.fromNormalization ≫ P.q
  obtain ⟨s, hgen, hs⟩ := extend_point P.f.fromNormalization (o ≫ P.f.toNormalization) P.b
    (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, P.centre])
  have hF : s ≫ F = 𝟙 _ := by unfold F; rw [← Category.assoc, hs, P.section_base]
  have w : (closed p ≫ s) ≫ F = 𝟙 _ ≫ closed p := by
    rw [Category.assoc, hF, Category.comp_id, Category.id_comp]
  let V := P.f.fromNormalization ⁻¹ᵁ P.U P.i₀
  refine ⟨s, hF, hgen.symm, pullback.lift _ _ w, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
    (pullback.fst F (closed p)) ⁻¹ᵁ V, fun z => ?_, ?_⟩
  · change P.f.fromNormalization ((pullback.fst F (closed p)) ((pullback.lift _ _ w) z)) ∈ P.U P.i₀
    rw [← Scheme.Hom.comp_apply (pullback.lift _ _ w) (pullback.fst F (closed p)) z, pullback.lift_fst, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply, hs]
    exact P.inside _
  · let := (P.f.app (P.U P.i₀)).hom.toAlgebra
    obtain ⟨d, φ, hφ, hk⟩ := P.chart
    let e : Γ(P.f.normalization,V) ≃+*
        integralClosure Γ(P.Y,P.U P.i₀) Γ(A,P.f ⁻¹ᵁ P.U P.i₀) :=
      (P.f.normalizationObjIso (P.aff P.i₀)).commRingCatIsoToRingEquiv
    exact (geomIntegral_chart F ((P.aff P.i₀).preimage P.f.fromNormalization)
      (φ.comp e.toRingHom) (hφ.comp e.surjective) (ker_precomp_equiv p φ e hk)).1

theorem Projection.model [IsProper π] [Smooth π] [GeometricallyIntegral π] (P : Projection π o) :
    HasModel π o := by
  have : IsIntegral A := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := P.affine
  have := P.proper
  have := generic_finite π P.q P.f P.overBase
  obtain ⟨e, he, ht⟩ := modelB_generic p π P.q P.f P.overBase
  obtain ⟨s, hs, hse, ht'⟩ := P.sectionAndOpen
  exact ⟨P.f.normalization, P.f.fromNormalization ≫ P.q, modelB_normal_of_smooth π P.f,
    P.properModel, modelB_flat p π P.q P.f, P.special, e, s, he, hs, by rw [ht, hse], ht'⟩

open MonoidalCategory CartesianMonoidalCategory MonObj in
theorem of_projection (P : ∀ (p : ℕ) [Fact p.Prime] (A : Over (Spec (.of ℚ_[p]))) [GrpObj A],
    IsProper A.hom → Smooth A.hom → GeometricallyIntegral A.hom →
      Nonempty (Projection A.hom η[A].left)) :
    type_of% @OMA.S_mo_364658.main := by
  intro p hp A grp proper smooth integral
  obtain ⟨Q⟩ := P p A proper smooth integral
  exact Q.model

end MO364658

namespace MO364658.Projective
open MvPolynomial HomogeneousLocalization
noncomputable section

variable {I R S : Type} [CommRing R] [CommRing S]

theorem scale_homogeneous (a b : MvPolynomial I R →+* S) (c : S)
    (hc : ∀ r, a (C r) = b (C r)) (hx : ∀ j, a (X j) = c * b (X j))
    {n : ℕ} {x : MvPolynomial I R} (h : x.IsHomogeneous n) :
    a x = c ^ n * b x := by
  rw [← x.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [monomial_eq, h.degree_eq_sum_deg_support hd, Finsupp.prod, map_mul, map_mul, hc,
    map_prod, map_prod]
  simp only [map_pow, hx, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

abbrev gr (I R : Type) [CommRing R] := homogeneousSubmodule I R
instance instGrade (I R : Type) [CommRing R] : GradedAlgebra (gr I R) := MvPolynomial.gradedAlgebra
abbrev RingAt (R : Type) [CommRing R] (i : I) := Away (gr I R) (X i)
abbrev Coords (i : I) := { j : I // j ≠ i }
abbrev PolyAt (R : Type) [CommRing R] (i : I) := MvPolynomial (Coords i) R

def scalar (I R : Type) [CommRing R] : R →+* gr I R 0 where
  toFun r := ⟨C r, isHomogeneous_C _ _⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' r s := Subtype.ext (map_add C r s)
  map_mul' r s := Subtype.ext (map_mul C r s)

theorem scalar_bijective (I R : Type) [CommRing R] : Function.Bijective (scalar I R) := by
  refine ⟨fun a b h => C_injective I R (congrArg Subtype.val h), ?_⟩
  rintro ⟨y,hy⟩
  rw [gr, homogeneousSubmodule_zero, Submodule.mem_one, MvPolynomial.algebraMap_eq] at hy
  obtain ⟨r,hr⟩ := hy
  exact ⟨r, Subtype.ext hr⟩

theorem Xmem (R : Type) [CommRing R] (i : I) : X i ∈ gr I R 1 := isHomogeneous_X R i

def ratio (R : Type) [CommRing R] (i j : I) : RingAt R i :=
  Away.isLocalizationElem (𝒜 := gr I R) (Xmem R i) (Xmem R j)

def coeffMap (R : Type) [CommRing R] (i : I) : R →+* RingAt R i :=
  (fromZeroRingHom (gr I R) (.powers (X i))).comp (scalar I R)

def coord (R : Type) [CommRing R] (i j : I) : PolyAt R i := by
  classical
  exact if h : j = i then 1 else X ⟨j,h⟩

theorem coord_self (R : Type) [CommRing R] (i : I) : coord R i i = 1 := by simp [coord]
theorem coord_ne (R : Type) [CommRing R] (i j : I) (h : j ≠ i) :
    coord R i j = X ⟨j,h⟩ := by simp [coord,h]

def setOne (R : Type) [CommRing R] (i : I) : MvPolynomial I R →+* PolyAt R i :=
  eval₂Hom C (coord R i)

theorem setOne_X (R : Type) [CommRing R] (i j : I) :
    setOne R i (X j) = coord R i j := by simp [setOne]

def dehom (R : Type) [CommRing R] (i : I) : RingAt R i →+* PolyAt R i :=
  (Localization.awayLift (setOne R i) (X i) (by rw [setOne_X, coord_self]; exact isUnit_one)).comp
    (algebraMap _ (Localization.Away (X i : MvPolynomial I R)))

theorem dehom_mk (R : Type) [CommRing R] (i : I) (n : ℕ) (x : MvPolynomial I R)
    (hx : x ∈ gr I R (n • (1 : ℕ))) :
    dehom R i (Away.mk (gr I R) (Xmem R i) n x hx) = setOne R i x := by
  rw [dehom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.awayLift_mk (setOne R i) (X i) x 1 (by rw [setOne_X, coord_self, mul_one]),
    one_pow, mul_one]

theorem dehom_ratio (R : Type) [CommRing R] (i j : I) :
    dehom R i (ratio R i j) = coord R i j := by
  unfold ratio Away.isLocalizationElem
  rw [dehom_mk, pow_one, setOne_X]

theorem dehom_coeff (R : Type) [CommRing R] (i : I) (r : R) :
    dehom R i (coeffMap R i r) = C r := by
  change Localization.awayLift (setOne R i) (X i) (by rw [setOne_X, coord_self]; exact isUnit_one) (Localization.mk (C r)
    (1 : Submonoid.powers (X i : MvPolynomial I R))) = _
  rw [Localization.mk_eq_mk', IsLocalization.mk'_one]
  simp [Localization.awayLift, IsLocalization.Away.lift, setOne]

theorem dehom_injective (R : Type) [CommRing R] (i : I) : Function.Injective (dehom R i) := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective (𝒜 := gr I R) (Xmem R i) y
  rw [dehom_mk]
  intro he
  let L := Localization.Away (X i : MvPolynomial I R)
  let a := algebraMap (MvPolynomial I R) L
  let b := algebraMap (RingAt R i) L
  let u : PolyAt R i →+* L := eval₂Hom (a.comp C) (fun j => b (ratio R i j.val))
  have H : a x = a (X i) ^ (n • (1 : ℕ)) * (u.comp (setOne R i)) x := by
    refine scale_homogeneous _ _ _ ?_ ?_ hx
    · intro r
      simp [u, setOne]
    · intro j
      rw [RingHom.comp_apply, setOne_X]
      by_cases h : j = i
      · rw [h, coord_self, map_one, mul_one]
      · rw [coord_ne _ _ _ h, show u (X ⟨j,h⟩) = b (ratio R i j) by simp [u]]
        change _ = _ * (ratio R i j).val
        unfold ratio Away.isLocalizationElem
        rw [Away.val_mk, Localization.mk_eq_mk', pow_one]
        simpa only [pow_one] using (IsLocalization.mk'_spec' L (X j) (⟨(X i)^1, 1, rfl⟩ :
          Submonoid.powers (X i : MvPolynomial I R))).symm
  rw [RingHom.comp_apply, he, map_zero, mul_zero] at H
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, zero_mul]
  exact H

theorem dehom_surjective (R : Type) [CommRing R] (i : I) : Function.Surjective (dehom R i) := by
  intro y
  induction y using MvPolynomial.induction_on with
  | C r => exact ⟨_, dehom_coeff R i r⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b, map_add _ _ _⟩
  | mul_X x j hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨a * ratio R i j.val, by rw [map_mul, dehom_ratio, coord_ne R i j.val j.property]⟩

def dehomEquiv (R : Type) [CommRing R] (i : I) : RingAt R i ≃+* PolyAt R i :=
  RingEquiv.ofBijective (dehom R i) ⟨dehom_injective R i, dehom_surjective R i⟩

end
end MO364658.Projective

namespace MO364658.Projective
open MvPolynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {I R : Type} [CommRing R]

abbrev Space (I R : Type) [CommRing R] := Proj (gr I R)
abbrev chart (R : Type) [CommRing R] (i : I) := Proj.basicOpen (gr I R) (X i)

def base (I R : Type) [CommRing R] : Space I R ⟶ Spec (.of R) :=
  Proj.toSpecZero (gr I R) ≫ Spec.map (CommRingCat.ofHom (scalar I R))

theorem adjoin_coord (I R : Type) [CommRing R] :
    Algebra.adjoin (gr I R 0) (Set.range (X : I → MvPolynomial I R)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  induction x using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ (scalar I R r)
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | mul_X x i hx => exact mul_mem (hx trivial) (Algebra.subset_adjoin ⟨i,rfl⟩)

theorem chart_cover (I R : Type) [CommRing R] : ⨆ i : I, chart R i = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (gr I R) X (fun i => ⟨1, Xmem R i⟩) (adjoin_coord I R)

theorem chart_affine (R : Type) [CommRing R] (i : I) : IsAffineOpen (chart R i) :=
  Proj.isAffineOpen_basicOpen (gr I R) _ (Xmem R i) zero_lt_one

theorem base_proper (I R : Type) [Finite I] [CommRing R] : IsProper (base I R) := by
  have h : Algebra.FiniteType (gr I R 0) (MvPolynomial I R) :=
    ⟨⟨(Set.finite_range X).toFinset, by rw [Set.Finite.coe_toFinset]; exact adjoin_coord I R⟩⟩
  have he : IsIso (CommRingCat.ofHom (scalar I R)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (scalar_bijective I R)
  unfold base
  infer_instance

def chartEquiv (R : Type) [CommRing R] (i : I) : Γ(Space I R, chart R i) ≃+* PolyAt R i :=
  (Proj.basicOpenIsoAway (gr I R) _ (Xmem R i) zero_lt_one).symm.commRingCatIsoToRingEquiv.trans
    (dehomEquiv R i)

def inc (R : Type) [CommRing R] (i : I) : Spec (.of (PolyAt R i)) ⟶ Space I R :=
  Spec.map (CommRingCat.ofHom (dehom R i)) ≫ Proj.awayι (gr I R) _ (Xmem R i) zero_lt_one

instance dehom_iso (R : Type) [CommRing R] (i : I) :
    IsIso (CommRingCat.ofHom (dehom R i)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (dehomEquiv R i).bijective

instance inc_open (R : Type) [CommRing R] (i : I) : IsOpenImmersion (inc R i) := by
  unfold inc
  infer_instance

theorem inc_range (R : Type) [CommRing R] (i : I) : (inc R i).opensRange = chart R i := by
  unfold inc
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

theorem inc_preimage (R : Type) [CommRing R] (i j : I) :
    inc R i ⁻¹ᵁ chart R j = PrimeSpectrum.basicOpen (coord R i j) := by
  rw [inc, Scheme.Hom.comp_preimage, chart,
    Proj.awayι_preimage_basicOpen (gr I R) (Xmem R i) zero_lt_one (Xmem R j) zero_lt_one,
    SpecMap_preimage_basicOpen]
  exact congrArg PrimeSpectrum.basicOpen (dehom_ratio R i j)

theorem inc_base (R : Type) [CommRing R] (i : I) :
    inc R i ≫ base I R = Spec.map (CommRingCat.ofHom (C : R →+* PolyAt R i)) := by
  rw [inc, base, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact dehom_coeff R i r

theorem inc_fromSpec (R : Type) [CommRing R] (i : I) :
    inc R i = Spec.map (CommRingCat.ofHom (chartEquiv R i).toRingHom) ≫
      (chart_affine R i).fromSpec := by
  let e := Proj.basicOpenIsoAway (gr I R) _ (Xmem R i) zero_lt_one
  have h1 : Spec.map e.hom ≫ Proj.awayι (gr I R) _ (Xmem R i) zero_lt_one =
      (chart_affine R i).fromSpec := by
    rw [Proj.awayι, ← Category.assoc, IsAffineOpen.fromSpec]
    congr 1
    rw [Iso.comp_inv_eq, Iso.eq_inv_comp, Proj.basicOpenIsoSpec_hom]
    simp [Proj.basicOpenToSpec, IsAffineOpen.isoSpec_hom, e, Proj.basicOpenIsoAway_hom]
  rw [← h1, ← Category.assoc, ← Spec.map_comp, inc]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change dehom R i r = dehom R i (e.inv (e.hom r))
  rw [Iso.hom_inv_id_apply]

end
end MO364658.Projective

namespace MO364658.Projective
open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {I R : Type} [CommRing R]

def localCoord (R : Type) [CommRing R] (i j : I) : Γ(Space I R, chart R i) :=
  (chartEquiv R i).symm (coord R i j)

theorem overlap (R : Type) [CommRing R] (i j : I) :
    chart R j ⊓ chart R i = (Space I R).basicOpen (localCoord R i j) := by
  have h : inc R i ⁻¹ᵁ (Space I R).basicOpen (localCoord R i j) =
      PrimeSpectrum.basicOpen (coord R i j) := by
    rw [inc_fromSpec, Scheme.Hom.comp_preimage, IsAffineOpen.fromSpec_preimage_basicOpen,
      SpecMap_preimage_basicOpen]
    exact congrArg PrimeSpectrum.basicOpen ((chartEquiv R i).apply_symm_apply _)
  rw [← inc_preimage] at h
  have hh := congrArg (fun U => inc R i ''ᵁ U) h
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
    inc_range, inf_eq_right.mpr (Scheme.basicOpen_le _ _)] at hh
  exact (inf_comm _ _).trans hh.symm

theorem coord_nonzero [Nontrivial R] (i j : I) : coord R i j ≠ 0 := by
  by_cases h : j = i
  · rw [h, coord_self]; exact one_ne_zero
  · rw [coord_ne _ _ _ h]; exact X_ne_zero _

theorem localCoord_nonzero [Nontrivial R] (i j : I) : localCoord R i j ≠ 0 :=
  fun h => coord_nonzero i j (((map_eq_zero_iff _ (chartEquiv R i).symm.injective).mp h))

variable {p : ℕ} [Fact p.Prime]

theorem poly_dvd_iff (q : MvPolynomial I ℤ_[p]) :
    (p : MvPolynomial I ℤ_[p]) ∣ q ↔ MvPolynomial.map PadicInt.toZMod q = 0 := by
  have h : ∀ r : ℤ_[p], PadicInt.toZMod r = 0 ↔ (p : ℤ_[p]) ∣ r := by
    intro r
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  simpa only [map_natCast] using C_dvd_iff_map_hom_eq_zero PadicInt.toZMod (p : ℤ_[p]) h q

theorem chart_regular (i j : I) (a b : Γ(Space I ℤ_[p],chart ℤ_[p] i))
    (hab : localCoord ℤ_[p] i j * a = (p : Γ(Space I ℤ_[p],chart ℤ_[p] i)) * b) :
    ∃ c, a = (p : Γ(Space I ℤ_[p],chart ℤ_[p] i)) * c := by
  let e := chartEquiv ℤ_[p] i
  have h : e (localCoord ℤ_[p] i j) = coord ℤ_[p] i j := e.apply_symm_apply _
  have h1 : (p : PolyAt ℤ_[p] i) ∣ coord ℤ_[p] i j * e a := by
    refine ⟨e b, ?_⟩
    rw [← h, ← map_mul, hab, map_mul, map_natCast]
  have h2 : MvPolynomial.map PadicInt.toZMod (coord ℤ_[p] i j) = coord (ZMod p) i j := by
    by_cases hij : j = i
    · rw [hij, coord_self, coord_self, map_one]
    · rw [coord_ne _ _ _ hij, coord_ne _ _ _ hij, map_X]
  rw [poly_dvd_iff, map_mul, h2] at h1
  obtain ⟨c, hc⟩ := (poly_dvd_iff (e a)).mpr ((mul_eq_zero.mp h1).resolve_left (coord_nonzero i j))
  exact ⟨e.symm c, e.injective (by rw [hc, map_mul, map_natCast, e.apply_symm_apply])⟩

theorem chart_domain (p : ℕ) [Fact p.Prime] (i : I) :
    IsDomain Γ(Space I ℤ_[p], chart ℤ_[p] i) :=
  (chartEquiv ℤ_[p] i).injective.isDomain _

theorem chart_normal (p : ℕ) [Fact p.Prime] (i : I) :
    IsIntegrallyClosed Γ(Space I ℤ_[p], chart ℤ_[p] i) :=
  IsIntegrallyClosed.of_equiv (chartEquiv ℤ_[p] i).symm

end
end MO364658.Projective

namespace MO364658.Projective
open MvPolynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

variable {I R S : Type} [CommRing R] [CommRing S]

def evalAway (F : MvPolynomial I R →+* S) (x : MvPolynomial I R) (h : IsUnit (F x)) :
    Away (gr I R) x →+* S :=
  (Localization.awayLift F x h).comp (algebraMap _ (Localization.Away x))

theorem evalAway_mul (F : MvPolynomial I R →+* S) (x y z : MvPolynomial I R)
    (hx : IsUnit (F x)) (hz : IsUnit (F z)) {m : ℕ} (hy : y ∈ gr I R m)
    (he : z = x * y) :
    (evalAway F z hz).comp (awayMap (gr I R) hy he) = evalAway F x hx := by
  apply RingHom.ext
  intro a
  rw [RingHom.comp_apply, evalAway, evalAway, RingHom.comp_apply, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.algebraMap_apply, val_awayMap]
  rw [← RingHom.comp_apply]
  apply RingHom.congr_fun
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  apply RingHom.ext
  intro t
  simp only [RingHom.comp_apply, Localization.awayLift, IsLocalization.Away.lift_eq]

theorem evalAway_chart (F : MvPolynomial I R →+* S) (i : I) (hi : IsUnit (F (X i)))
    (u : PolyAt R i →+* S) (hc : ∀ r, F (C r) = u (C r))
    (hx : ∀ j, F (X j) = F (X i) * u (coord R i j)) :
    u.comp (dehom R i) = evalAway F (X i) hi := by
  apply RingHom.ext
  intro a
  obtain ⟨n,x,hx',rfl⟩ := Away.mk_surjective (𝒜 := gr I R) (Xmem R i) a
  rw [RingHom.comp_apply, dehom_mk, evalAway, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  have hs : F x = F (X i) ^ (n • (1 : ℕ)) * (u.comp (setOne R i)) x := by
    refine scale_homogeneous _ _ _ ?_ ?_ hx'
    · intro r
      simp [hc, setOne]
    · intro j
      rw [RingHom.comp_apply, setOne_X, hx j]
  simp only [smul_eq_mul, mul_one, RingHom.comp_apply] at hs
  symm
  rw [Localization.awayLift, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simpa only [map_pow] using hs

theorem transition_aux (F : MvPolynomial I R →+* S) (i j : I) (hi : IsUnit (F (X i)))
    (u : PolyAt R i →+* S) (hc : ∀ r, F (C r) = u (C r))
    (hx : ∀ k, F (X k) = F (X i) * u (coord R i k)) {z : MvPolynomial I R}
    (he : z = X i * X j) (hz : IsUnit (F z)) :
    Spec.map (CommRingCat.ofHom u) ≫ inc R i =
      Spec.map (CommRingCat.ofHom (evalAway F z hz)) ≫
      Proj.awayι (gr I R) z (he ▸ SetLike.mul_mem_graded (Xmem R i) (Xmem R j))
        (by decide : 0 < 1 + 1) := by
  rw [inc, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    evalAway_chart F i hi u hc hx, ← evalAway_mul F (X i) (X j) z hi hz (Xmem R j) he,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]

theorem transition (F : MvPolynomial I R →+* S) (i j : I)
    (hi : IsUnit (F (X i))) (hj : IsUnit (F (X j))) (u : PolyAt R i →+* S) (v : PolyAt R j →+* S)
    (hc : ∀ r, F (C r) = u (C r)) (hc' : ∀ r, F (C r) = v (C r))
    (hx : ∀ k, F (X k) = F (X i) * u (coord R i k))
    (hx' : ∀ k, F (X k) = F (X j) * v (coord R j k)) :
    Spec.map (CommRingCat.ofHom u) ≫ inc R i = Spec.map (CommRingCat.ofHom v) ≫ inc R j := by
  have hz : IsUnit (F (X i * X j)) := by rw [map_mul]; exact hi.mul hj
  exact (transition_aux F i j hi u hc hx rfl hz).trans
    (transition_aux F j i hj v hc' hx' (mul_comm _ _) hz).symm

end
end MO364658.Projective

namespace MO364658
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

theorem generic_dominant (A : Scheme.{0}) [IsIntegral A] :
    IsDominant (A.fromSpecStalk (genericPoint A)) := by
  constructor
  intro x
  have h : ({genericPoint A} : Set A) ⊆ Set.range (A.fromSpecStalk (genericPoint A)) :=
    Set.singleton_subset_iff.mpr ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  exact closure_mono h (by rw [(genericPoint_spec A).def]; trivial)

theorem glue_generic {A Y : Scheme.{0}} [IsIntegral A] [Y.IsSeparated]
    {I : Type} (V : I → A.Opens) (hV : ∀ i, IsAffineOpen (V i)) [∀ i, Nonempty (V i)]
    (hcov : ⨆ i, V i = ⊤) (u : ∀ i, Spec Γ(A,V i) ⟶ Y)
    (h : ∀ i j, Spec.map (A.germToFunctionField (V i)) ≫ u i =
      Spec.map (A.germToFunctionField (V j)) ≫ u j) :
    ∃ f : A ⟶ Y, ∀ i, (hV i).fromSpec ≫ f = u i := by
  let 𝒰 := A.openCoverOfIsOpenCover V hcov
  let v : ∀ i, (V i).toScheme ⟶ Y := fun i => (hV i).isoSpec.hom ≫ u i
  let a : ∀ i, Spec A.functionField ⟶ (V i).toScheme :=
    fun i => Spec.map (A.germToFunctionField (V i)) ≫ (hV i).isoSpec.inv
  have ha : ∀ i, a i ≫ (V i).ι = A.fromSpecStalk (genericPoint A) := by
    intro i
    rw [show a i = Spec.map (A.germToFunctionField (V i)) ≫ (hV i).isoSpec.inv from rfl,
      Category.assoc, IsAffineOpen.isoSpec_inv_ι]
    exact (hV i).fromSpecStalk_eq_fromSpecStalk
      (((genericPoint_spec A).mem_open_set_iff (V i).isOpen).mpr (by simpa using ‹∀ i, Nonempty (V i)› i))
  have compat : ∀ i j, pullback.fst (V i).ι (V j).ι ≫ v i =
      pullback.snd (V i).ι (V j).ι ≫ v j := by
    intro i j
    have w := (ha i).trans (ha j).symm
    let d := pullback.lift (a i) (a j) w
    have hd : IsDominant (d ≫ pullback.fst (V i).ι (V j).ι ≫ (V i).ι) := by
      rw [← Category.assoc, show d ≫ _ = a i from pullback.lift_fst _ _ _, ha]
      exact generic_dominant A
    have hd' := IsDominant.of_comp_of_isOpenImmersion d (pullback.fst (V i).ι (V j).ι ≫ (V i).ι)
    have hr : AlgebraicGeometry.IsReduced (pullback (V i).ι (V j).ι) := isReduced_of_isOpenImmersion (pullback.fst (V i).ι (V j).ι)
    apply ext_of_isDominant d
    simp only [d, pullback.lift_fst_assoc, pullback.lift_snd_assoc, a, v, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact h i j
  refine ⟨𝒰.glueMorphisms v compat, fun i => ?_⟩
  have hv : (V i).ι ≫ 𝒰.glueMorphisms v compat = v i := 𝒰.ι_glueMorphisms v compat i
  rw [← (hV i).isoSpec_inv_ι, Category.assoc, hv]
  exact Iso.inv_hom_id_assoc _ _

end MO364658

namespace MO364658.Projective
open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section
variable {I R : Type} [CommRing R] {A : Scheme.{0}} [IsIntegral A]

/-- Regular expressions for a tuple of homogeneous coordinates on an integral scheme. -/
structure System (α : A ⟶ Spec (.of R)) (I : Type) where
  V : I → A.Opens
  aff : ∀ i, IsAffineOpen (V i)
  nonempty : ∀ i, Nonempty (V i)
  cover : ⨆ i, V i = ⊤
  u : ∀ i, PolyAt R i →+* Γ(A,V i)
  scalars : ∀ i r, u i (C r) = (Spec.preimage ((aff i).fromSpec ≫ α)).hom r
  x : I → A.functionField
  nz : ∀ i, x i ≠ 0
  expressions : ∀ i j, letI := nonempty i
    x j = x i * A.germToFunctionField (V i) (u i (coord R i j))
  overlap : ∀ i j, A.basicOpen (u i (coord R i j)) = V j ⊓ V i

variable {α : A ⟶ Spec (.of R)}

theorem generic_fromSpec {V : A.Opens} (hV : IsAffineOpen V) [Nonempty V] :
    Spec.map (A.germToFunctionField V) ≫ hV.fromSpec = A.fromSpecStalk (genericPoint A) :=
  hV.fromSpecStalk_eq_fromSpecStalk
    (((genericPoint_spec A).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›))

theorem System.exists_map (D : System α I) :
    ∃ f : A ⟶ Space I R, ∀ i, (D.aff i).fromSpec ≫ f =
      Spec.map (CommRingCat.ofHom (D.u i)) ≫ inc R i := by
  have := D.nonempty
  let c := Spec.preimage (A.fromSpecStalk (genericPoint A) ≫ α)
  let F := eval₂Hom c.hom D.x
  let u := fun i => (A.germToFunctionField (D.V i)).hom.comp (D.u i)
  have hC : ∀ i r, F (C r) = u i (C r) := by
    intro i r
    have hc : c = Spec.preimage ((D.aff i).fromSpec ≫ α) ≫ A.germToFunctionField (D.V i) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, generic_fromSpec]
    rw [show F (C r) = c.hom r from eval₂Hom_C _ _ _, hc]
    simp only [u, RingHom.comp_apply, D.scalars, CommRingCat.hom_comp]
  have hX : ∀ i j, F (X j) = F (X i) * u i (coord R i j) := by
    intro i j
    simp only [F, eval₂Hom_X']
    exact D.expressions i j
  have hu : ∀ i, IsUnit (F (X i)) := fun i => by
    rw [show F (X i) = D.x i from eval₂Hom_X' _ _ _]
    exact IsUnit.mk0 _ (D.nz i)
  apply glue_generic D.V D.aff D.cover
  intro i j
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact transition F i j (hu i) (hu j) (u i) (u j) (hC i) (hC j) (hX i) (hX j)

variable (D : System α I) (f : A ⟶ Space I R)
    (hf : ∀ i, (D.aff i).fromSpec ≫ f = Spec.map (CommRingCat.ofHom (D.u i)) ≫ inc R i)
include hf

theorem System.preimage (j : I) : f ⁻¹ᵁ chart R j = D.V j := by
  have h : ∀ i, f ⁻¹ᵁ chart R j ⊓ D.V i = D.V j ⊓ D.V i := by
    intro i
    have he : (D.aff i).fromSpec ⁻¹ᵁ (f ⁻¹ᵁ chart R j) =
        PrimeSpectrum.basicOpen (D.u i (coord R i j)) := by
      rw [← Scheme.Hom.comp_preimage, hf, Scheme.Hom.comp_preimage, inc_preimage,
        SpecMap_preimage_basicOpen]
      rfl
    have h' := congrArg (fun U => (D.aff i).fromSpec ''ᵁ U) he
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, IsAffineOpen.opensRange_fromSpec,
      IsAffineOpen.fromSpec_image_basicOpen, D.overlap] at h'
    exact (inf_comm _ _).trans h'
  ext a
  have ha : a ∈ ⨆ i, D.V i := by rw [D.cover]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ha
  exact ⟨fun hx => (show a ∈ D.V j ⊓ D.V i from (h i).le (show a ∈ _ from ⟨hx,hi⟩)).1,
    fun hx => (show a ∈ f ⁻¹ᵁ chart R j ⊓ D.V i from (h i).ge (show a ∈ _ from ⟨hx,hi⟩)).1⟩

theorem System.affine : IsAffineHom f := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro y
  have hy : y ∈ ⨆ i : I, chart R i := by rw [chart_cover I R]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
  refine ⟨_,hi,chart_affine R i,?_⟩
  rw [D.preimage f hf i]
  exact D.aff i

theorem System.over_base (i : I) : f ≫ base I R = α := by
  have := D.nonempty i
  have hd : IsDominant (Spec.map (A.germToFunctionField (D.V i)) ≫ (D.aff i).fromSpec) := by
    rw [generic_fromSpec]; exact generic_dominant A
  have hd' := IsDominant.of_comp _ _ (H := hd)
  apply ext_of_isDominant (D.aff i).fromSpec
  rw [← Category.assoc, hf, Category.assoc, inc_base, ← Spec.map_comp,
    ← Spec.map_preimage ((D.aff i).fromSpec ≫ α), Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact D.scalars i

theorem System.app (i : I) :
    (f.appLE (chart R i) (D.V i) (D.preimage f hf i).ge).hom =
      (D.u i).comp (chartEquiv R i).toRingHom := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec f (chart_affine R i) (D.aff i)
    (D.preimage f hf i).ge
  rw [hf, inc_fromSpec, ← Category.assoc, ← Spec.map_comp,
    cancel_mono, Spec.map_inj] at e
  exact congrArg CommRingCat.Hom.hom e

end
end MO364658.Projective

namespace MO364658

variable {p : ℕ} [Fact p.Prime]

def DiscOrder {P B : Type} [CommRing P] [CommRing B] (p : ℕ) (τ : P →+* B) : Prop :=
  ∃ (d : ℕ) (C : Subring B) (φ : C →+* MvPolynomial (Fin d) (ZMod p)),
    Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {(p : C)} ∧
    ∀ x, x ∈ C ↔ τ.IsIntegralElem x

theorem integralElem_comp_equiv {P Q B : Type} [CommRing P] [CommRing Q] [CommRing B]
    (e : P ≃+* Q) (τ : Q →+* B) (x : B) :
    (τ.comp e.toRingHom).IsIntegralElem x ↔ τ.IsIntegralElem x := by
  refine ⟨RingHom.IsIntegralElem.of_comp, fun hx => ?_⟩
  have h : (τ.comp e.toRingHom).comp e.symm.toRingHom = τ := by
    ext a
    simp
  apply RingHom.IsIntegralElem.of_comp (f := e.symm.toRingHom)
  rwa [h]

theorem DiscOrder.precomp {P Q B : Type} [CommRing P] [CommRing Q] [CommRing B]
    {n : ℕ} {τ : Q →+* B} (h : DiscOrder n τ) (e : P ≃+* Q) :
    DiscOrder n (τ.comp e.toRingHom) := by
  obtain ⟨d,C,φ,hs,hk,he⟩ := h
  exact ⟨d,C,φ,hs,hk,fun x => (he x).trans (integralElem_comp_equiv e τ x).symm⟩

theorem DiscOrder.integralClosure_chart {P B : Type} [CommRing P] [CommRing B] {n : ℕ}
    {τ : P →+* B} (h : DiscOrder n τ) :
    letI := τ.toAlgebra
    ∃ (d : ℕ) (φ : integralClosure P B →+* MvPolynomial (Fin d) (ZMod n)),
      Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {(n : integralClosure P B)} := by
  let := τ.toAlgebra
  obtain ⟨d,C,φ,hs,hk,he⟩ := h
  have hC : (integralClosure P B).toSubring = C := by
    ext x
    exact (he x).symm
  let e : integralClosure P B ≃+* C := RingEquiv.subringCongr hC
  exact ⟨d,φ.comp e.toRingHom,hs.comp e.surjective,ker_precomp_equiv n φ e hk⟩

namespace Projective
open MvPolynomial
variable {I : Type} {A : Scheme.{0}} [IsIntegral A] {π : A ⟶ Spec (.of ℚ_[p])}
  {o : Spec (.of ℚ_[p]) ⟶ A}

theorem space_integral (p : ℕ) [Fact p.Prime] (i : I) : IsIntegral (Space I ℤ_[p]) := by
  have := chart_domain p i
  have hU : IsIntegral (chart ℤ_[p] i).toScheme := IsIntegral.of_isIso (chart_affine ℤ_[p] i).isoSpec.inv
  refine isIntegral_of_charts (chart ℤ_[p] i) (chart ℤ_[p]) (chart_affine ℤ_[p])
    (chart_cover I ℤ_[p]) (fun j => localCoord ℤ_[p] j i) ?_ ?_
  · intro j a ha
    have := chart_domain p j
    exact (mul_eq_zero.mp ha).resolve_left (localCoord_nonzero j i)
  · intro j
    rw [← overlap]
    exact inf_le_left

theorem System.dominant {α : A ⟶ Spec (.of ℤ_[p])} (D : System α I) (i : I)
    (hi : Function.Injective (D.u i)) (f : A ⟶ Space I ℤ_[p])
    (hf : (D.aff i).fromSpec ≫ f = Spec.map (CommRingCat.ofHom (D.u i)) ≫ inc ℤ_[p] i) :
    IsDominant f := by
  have := space_integral p i
  have hd : IsDominant (Spec.map (CommRingCat.ofHom (D.u i))) := by
    constructor
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (D.u i)).mpr
      ((RingHom.injective_iff_ker_eq_bot _ |>.mp hi).le.trans bot_le)
  have hd' : IsDominant (inc ℤ_[p] i) :=
    ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace _ (inc ℤ_[p] i).isOpenEmbedding.isOpenMap⟩
  have : IsDominant ((D.aff i).fromSpec ≫ f) := by rw [hf]; infer_instance
  exact IsDominant.of_comp (D.aff i).fromSpec f

omit [IsIntegral A] in
theorem disc_from_appLE {Y : Scheme.{0}} (f : A ⟶ Y) (p : ℕ) {U : Y.Opens} {V : A.Opens}
    (hV : f ⁻¹ᵁ U = V) (hd : DiscOrder p (f.appLE U V hV.ge).hom) :
    letI := (f.app U).hom.toAlgebra
    ∃ (d : ℕ) (φ : integralClosure Γ(Y,U) Γ(A,f ⁻¹ᵁ U) →+* MvPolynomial (Fin d) (ZMod p)),
      Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {(p : integralClosure Γ(Y,U) Γ(A,f ⁻¹ᵁ U))} := by
  subst V
  rw [Scheme.Hom.appLE_eq_app] at hd
  exact hd.integralClosure_chart

theorem System.projection [Finite I] (D : System (π ≫ generic p) I) (i : I)
    (hi : Function.Injective (D.u i)) (hd : DiscOrder p (D.u i))
    (ev : Γ(A,D.V i) →+* ℚ_[p]) (ho : o = Spec.map (CommRingCat.ofHom ev) ≫ (D.aff i).fromSpec)
    (w : o ≫ π = 𝟙 _) (a : Coords i → ℤ_[p])
    (ha : ∀ j, ev (D.u i (X j)) = algebraMap ℤ_[p] ℚ_[p] (a j)) :
    Nonempty (Projection π o) := by
  obtain ⟨f,hf⟩ := D.exists_map
  have haff : IsAffineHom f := D.affine f hf
  have hdom : IsDominant f := D.dominant i hi f (hf i)
  have := space_integral p i
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  let b := Spec.map (CommRingCat.ofHom (eval a)) ≫ inc ℤ_[p] i
  have hov := D.over_base f hf i
  have hb : b ≫ base I ℤ_[p] = 𝟙 _ := by
    unfold b
    rw [Category.assoc, inc_base, ← Spec.map_comp]
    have he : (eval a).comp C = RingHom.id ℤ_[p] := by ext; simp
    rw [← CommRingCat.ofHom_comp, he, CommRingCat.ofHom_id, Spec.map_id]
  have he : o ≫ f = generic p ≫ b := by
    have hsc : Spec.map (CommRingCat.ofHom (ev.comp ((D.u i).comp C))) = generic p := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        ← inc_base, ← Category.assoc _ (inc ℤ_[p] i), ← hf, ← Category.assoc, ← Category.assoc, ← ho,
        Category.assoc, hov, ← Category.assoc, w, Category.id_comp]
    have hc := Spec.map_injective hsc
    have hu : ev.comp (D.u i) = (algebraMap ℤ_[p] ℚ_[p]).comp (eval a) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [RingHom.comp_apply (algebraMap ℤ_[p] ℚ_[p]), eval_C]
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hc) r
      · intro j
        simpa only [RingHom.comp_apply, eval_X] using ha j
    rw [ho, Category.assoc, hf, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hu, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  refine ⟨⟨Space I ℤ_[p],base I ℤ_[p],base_proper I ℤ_[p],f,haff,hov,I,chart ℤ_[p],chart_affine ℤ_[p],
    chart_cover I ℤ_[p],i,fun j => localCoord ℤ_[p] j i,fun j => localCoord_nonzero j i,
    fun j => Projective.overlap ℤ_[p] j i,chart_domain p,chart_normal p,fun j => f.app_injective _,
    fun j => chart_regular j i,b,hb,he,?_,?_⟩⟩
  · intro z
    rw [← inc_range]
    exact Set.mem_range_self _
  · apply disc_from_appLE f p (D.preimage f hf i)
    rw [D.app f hf i]
    exact hd.precomp _

end Projective
end MO364658

namespace MO364658
section
variable {P S : Type*} [CommRing P] [IsDomain P] [CommRing S] [IsDomain S] [Algebra P S]

omit [IsDomain P] in
theorem integral_after_denom (T : Submonoid P) (u : Set S) (hfin : u.Finite) (x : S)
    (h : ∀ y : S, ∃ t ∈ T, t • y ∈ Submodule.span P u) :
    ∃ t ∈ T, IsIntegral P (algebraMap P S t * x) := by
  classical
  let v := insert (1 : S) u
  have hv : v.Finite := hfin.insert _
  let := hv.fintype
  let M := Submodule.span P v
  have h1 : (1 : S) ∈ M := Submodule.subset_span (Set.mem_insert _ _)
  have hM : M ≠ ⊥ := fun he => one_ne_zero (show (1 : S) ∈ (⊥ : Submodule P S) from he ▸ h1)
  have h' : ∀ y : v, ∃ t ∈ T, t • (x * y.1) ∈ M := by
    intro y
    obtain ⟨t,ht,he⟩ := h (x * y.1)
    exact ⟨t,ht,Submodule.span_mono (Set.subset_insert _ _) he⟩
  choose d hd he using h'
  let t := ∏ y, d y
  refine ⟨t,T.prod_mem (fun y _ => hd y),
    isIntegral_of_smul_mem_submodule M hM (Submodule.fg_span hv) _ ?_⟩
  intro z hz
  change algebraMap P S t * x * z ∈ M
  induction hz using Submodule.span_induction with
  | mem y hy =>
    let a : v := ⟨y,hy⟩
    obtain ⟨s,hs⟩ : d a ∣ t := Finset.dvd_prod_of_mem d (Finset.mem_univ a)
    rw [hs, map_mul, mul_comm (algebraMap P S (d a)), mul_assoc, mul_assoc,
      ← Algebra.smul_def, ← Algebra.smul_def]
    exact M.smul_mem s (he a)
  | zero => rw [mul_zero]; exact M.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact M.add_mem hy hz
  | smul a y _ hy => rw [mul_smul_comm]; exact M.smul_mem a hy

variable {J : Type*} [Fintype J] {E : Type*} [CommRing E]

theorem denom_at_prime [WfDvdMonoid P] {w : P} (hw : Prime w)
    (hinj : Function.Injective (algebraMap P S)) (ψ : S →+* E)
    (hw0 : ψ (algebraMap P S w) = 0) (b : J → S)
    (hind : ∀ a : J → P, ψ (∑ j, a j • b j) = 0 → ∀ j, w ∣ a j)
    (hd : ∀ v : Option J → S, ¬ LinearIndependent P v) (x : S) :
    ∃ t : P, ¬w ∣ t ∧ t • x ∈ Submodule.span P (Set.range b) := by
  let v := fun i : Option J => Option.elim i (-x) b
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp (hd v)
  obtain ⟨n,hn⟩ := FiniteMultiplicity.of_prime_left hw hi
  suffices aux : ∀ n : ℕ, ∀ a : Option J → P, ∑ j, a j • v j = 0 → ¬ w ^ n ∣ a i →
      ∃ t : P, ¬w ∣ t ∧ t • x ∈ Submodule.span P (Set.range b) from aux _ a ha hn
  intro m
  induction m with
  | zero => intro a _ h; exact (h (by simp)).elim
  | succ m ih =>
    intro a ha h
    have h1 : ∑ j, a (some j) • b j = a none • x := by
      rw [Fintype.sum_option] at ha
      change a none • (-x) + ∑ j, a (some j) • b j = 0 at ha
      rw [smul_neg, neg_add_eq_zero] at ha
      exact ha.symm
    by_cases ht : w ∣ a none
    · have hall : ∀ j, w ∣ a j := by
        have h0 : ψ (∑ j, a (some j) • b j) = 0 := by
          obtain ⟨t,ht⟩ := ht
          rw [h1,ht,mul_smul,Algebra.smul_def,map_mul,hw0,zero_mul]
        rintro (_|j)
        · exact ht
        · exact hind _ h0 j
      choose c hc using hall
      refine ih c ?_ ?_
      · have hm : algebraMap P S w ≠ 0 := fun hz => hw.ne_zero (hinj (by rw [hz,map_zero]))
        apply mul_left_cancel₀ hm
        rw [mul_zero,← Algebra.smul_def,Finset.smul_sum]
        simpa only [hc,mul_smul] using ha
      · rintro ⟨s,hs⟩
        apply h
        exact ⟨s, by rw [hc,hs,pow_succ',mul_assoc]⟩
    · exact ⟨a none,ht,(Submodule.mem_span_range_iff_exists_fun P).mpr ⟨_,h1⟩⟩
end
end MO364658

namespace MO364658
section
variable {P S : Type} [CommRing P] [CommRing S]

def ClearIntegral (p : ℕ) (τ : P →+* S) : Prop :=
  ∀ x, ∃ n : ℕ, τ.IsIntegralElem ((p : S) ^ n * x)

theorem clear_of_span [IsDomain S] {p : ℕ} (τ : P →+* S)
    (h : letI := τ.toAlgebra
         ∃ s : Finset S, ∀ r : S,
            ∃ n : ℕ, (p : P) ^ n • r ∈ Submodule.span P (s : Set S)) :
    ClearIntegral p τ := by
  let := τ.toAlgebra
  intro x
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht,hi⟩ := integral_after_denom (Submonoid.powers (p : P)) (s : Set S) s.finite_toSet x
    (fun y => by
      obtain ⟨n,hn⟩ := hs y
      exact ⟨_,(Submonoid.mem_powers_iff _ _).mpr ⟨n,rfl⟩,hn⟩)
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp ht
  rw [map_pow,map_natCast] at hi
  exact ⟨n,hi⟩

theorem integral_of_rank [IsDomain P] [IsIntegrallyClosed P] [WfDvdMonoid P]
    [IsDomain S] {J E : Type} [Fintype J] [CommRing E] {p : ℕ} (hw : Prime (p : P))
    (τ : P →+* S) (hinj : Function.Injective τ) (hclear : ClearIntegral p τ)
    (ψ : S →+* E) (hw0 : ψ (p : S) = 0) (b : J → S)
    (hind : ∀ a : J → P, (∑ j, ψ (τ (a j)) * ψ (b j)) = 0 → ∀ j, (p : P) ∣ a j)
    (hd : letI := τ.toAlgebra
          ∀ v : Option J → S, ¬ LinearIndependent P v) (x : S) : τ.IsIntegralElem x := by
  let := τ.toAlgebra
  have hprime : (Ideal.span {(p : P)}).IsPrime := (Ideal.span_singleton_prime hw.ne_zero).mpr hw
  let T := (Ideal.span {(p : P)}).primeCompl
  have h : ∀ y : S, ∃ t ∈ T, t • y ∈ Submodule.span P (Set.range b) := by
    intro y
    obtain ⟨t,ht,he⟩ := denom_at_prime hw hinj ψ (by rw [map_natCast,hw0]) b
      (fun a ha => hind a (by simp only [Algebra.smul_def,map_sum,map_mul] at ha; exact ha)) hd y
    exact ⟨t,Ideal.mem_primeCompl_iff.mpr (mt Ideal.mem_span_singleton.mp ht),he⟩
  obtain ⟨t,ht,he⟩ := integral_after_denom T _ (Set.finite_range b) x h
  have ht' : ¬(p : P) ∣ t := mt Ideal.mem_span_singleton.mpr (Ideal.mem_primeCompl_iff.mp ht)
  obtain ⟨n,hn⟩ := hclear x
  refine isIntegral_of_mul hinj ((p : P) ^ n) t (pow_ne_zero _ hw.ne_zero)
    (fun h0 => ht' (h0 ▸ dvd_zero _)) ?_ x ?_ he
  · have hreg : ∀ a b : P, t * a = (p : P) * b → ∃ c, a = (p : P) * c :=
      fun a b hab => (hw.dvd_or_dvd ⟨b,hab⟩).resolve_left ht'
    simpa only [pow_one] using pow_reg hw.ne_zero hreg 1 n
  · rw [map_pow,map_natCast]
    exact hn

theorem disc_of_rank [IsDomain P] [IsIntegrallyClosed P] [WfDvdMonoid P]
    [IsDomain S] {J : Type} [Fintype J] {p : ℕ} [Fact p.Prime] (hw : Prime (p : P))
    (τ : P →+* S) (hinj : Function.Injective τ) (hclear : ClearIntegral p τ)
    (hp : IsUnit (p : S)) (B : Subring S) (hB : ∀ a, τ a ∈ B)
    (hdens : ∀ x : S, ∃ n : ℕ, (p : S) ^ n * x ∈ B)
    {d : ℕ} (ψ : B →+* MvPolynomial (Fin d) (ZMod p)) (hs : Function.Surjective ψ)
    (hk : RingHom.ker ψ = Ideal.span {(p : B)}) (b : J → B)
    (hind : ∀ a : J → P, (∑ j, ψ (τ.codRestrict B hB (a j)) * ψ (b j)) = 0 → ∀ j, (p : P) ∣ a j)
    (hd : letI := (τ.codRestrict B hB).toAlgebra
          ∀ v : Option J → B, ¬ LinearIndependent P v) : DiscOrder p τ := by
  let u := τ.codRestrict B hB
  have hu : B.subtype.comp u = τ := rfl
  have hclear' : ClearIntegral p u := by
    intro x
    obtain ⟨n,hn⟩ := hclear x.1
    refine ⟨n,RingHom.IsIntegralElem.of_map B.subtype_injective ?_⟩
    rw [hu,map_mul,map_pow,map_natCast]
    exact hn
  refine ⟨d,B,ψ,hs,hk,fun x => ⟨fun hx => ?_,fun hi => ?_⟩⟩
  · have hi : Function.Injective u := fun _ _ h => hinj (congrArg B.subtype h)
    have hp0 : ψ (p : B) = 0 := by
      rw [← RingHom.mem_ker,hk]
      exact Ideal.mem_span_singleton_self _
    exact (integral_of_rank hw u hi hclear' ψ hp0 b hind hd ⟨x,hx⟩).map B.subtype
  · obtain ⟨n,hn⟩ := hdens x
    exact mem_of_integral B ψ p hp hk n x hn (integral_through τ B hB hi)
end
end MO364658

namespace MO364658
section
variable {p : ℕ} [Fact p.Prime] {A Y : Scheme.{0}}

theorem clear_on_chart (π : A ⟶ Spec (.of ℚ_[p])) [IsProper π] [IsIntegral A]
    (q : Y ⟶ Spec (.of ℤ_[p])) [IsProper q] (f : A ⟶ Y) [IsAffineHom f]
    (h : f ≫ q = π ≫ generic p) {U : Y.Opens} (hU : IsAffineOpen U) {V : A.Opens}
    [Nonempty V] (he : f ⁻¹ᵁ U = V) : ClearIntegral p (f.appLE U V he.ge).hom := by
  subst V
  rw [Scheme.Hom.appLE_eq_app]
  let g := pullback.fst q (generic p)
  have hg : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback q (generic p)).flip inferInstance
  let j := pullback.lift f π h
  have hj : IsFinite j := generic_finite π q f h
  have e : f = j ≫ g := (pullback.lift_fst _ _ _).symm
  apply clear_of_span
  rw [e]
  exact finite_on_chart_aux g j hU _ (generic_range q U)

namespace Projective
open MvPolynomial
variable {I : Type} [Finite I] [IsIntegral A] {π : A ⟶ Spec (.of ℚ_[p])} [IsProper π]

theorem System.clear (D : System (π ≫ generic p) I) (i : I) : ClearIntegral p (D.u i) := by
  obtain ⟨f,hf⟩ := D.exists_map
  have : IsAffineHom f := D.affine f hf
  have := D.nonempty i
  have := base_proper I ℤ_[p]
  have hc := clear_on_chart π _ f (D.over_base f hf i) (chart_affine ℤ_[p] i) (D.preimage f hf i)
  rw [D.app f hf i] at hc
  intro x
  obtain ⟨n,hn⟩ := hc x
  exact ⟨n, RingHom.IsIntegralElem.of_comp hn⟩

omit [Finite I] in
theorem poly_prime (p : ℕ) [Fact p.Prime] (I : Type) :
    Prime (p : MvPolynomial I ℤ_[p]) := by
  refine ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero, ?_, ?_⟩
  · intro hu
    have h := (poly_dvd_iff (1 : MvPolynomial I ℤ_[p])).mp (isUnit_iff_dvd_one.mp hu)
    exact one_ne_zero (by rw [← h,map_one])
  · intro a b hab
    rw [poly_dvd_iff,map_mul,mul_eq_zero] at hab
    rwa [poly_dvd_iff,poly_dvd_iff]

end Projective
end
end MO364658

namespace MO364658
section
variable {P S : Type} [CommRing P] [IsDomain P] [WfDvdMonoid P] [CommRing S] [IsDomain S]

theorem inj_of_indep {J E : Type} [Nonempty J] [Fintype J] [CommRing E]
    {w : P} (hw : Prime w) (τ : P →+* S) (ht : τ w ≠ 0)
    (ψ : S →+* E) (b : J → S)
    (hind : ∀ a : J → P, (∑ j, ψ (τ (a j)) * ψ (b j)) = 0 → ∀ j, w ∣ a j) :
    Function.Injective τ := by
  classical
  suffices hzero : ∀ a, τ a = 0 → a = 0 from
    fun a b h => sub_eq_zero.mp (hzero (a-b) (by rw [map_sub,h,sub_self]))
  intro a ha
  by_contra h
  obtain ⟨m,hm⟩ := FiniteMultiplicity.of_prime_left hw h
  suffices aux : ∀ n : ℕ, ∀ x : P, τ x = 0 → w ^ n ∣ x from hm (aux _ a ha)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    let i := Classical.arbitrary J
    have hx' : w ∣ x := by
      have h0 := hind (fun j => if j = i then x else 0) (by
        apply Finset.sum_eq_zero
        intro j _
        split <;> simp [hx]) i
      simpa using h0
    obtain ⟨y,rfl⟩ := hx'
    rw [map_mul] at hx
    rw [pow_succ']
    exact mul_dvd_mul_left w (ih y ((mul_eq_zero.mp hx).resolve_left ht))

end
namespace Projective
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {A : Scheme.{0}} [IsIntegral A]
    {π : A ⟶ Spec (.of ℚ_[p])} {I : Type}

omit [IsIntegral A] in
theorem p_unit (π : A ⟶ Spec (.of ℚ_[p])) (V : A.Opens) : IsUnit (p : Γ(A,V)) := by
  let ψ : ℚ_[p] →+* Γ(A,V) :=
    (π.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of ℚ_[p])).inv.hom
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simpa using (isUnit_iff_ne_zero.mpr hp).map ψ

structure DiscData (D : System (π ≫ generic p) I) (i : I) where
  J : Type
  fin : Fintype J
  nonempty : Nonempty J
  B : Subring Γ(A,D.V i)
  contains : ∀ a, D.u i a ∈ B
  dense : ∀ x : Γ(A,D.V i), ∃ n : ℕ, (p : Γ(A,D.V i)) ^ n * x ∈ B
  dim : ℕ
  ψ : B →+* MvPolynomial (Fin dim) (ZMod p)
  surj : Function.Surjective ψ
  ker : RingHom.ker ψ = Ideal.span {(p : B)}
  b : J → B
  indep : letI := fin
    ∀ a : J → PolyAt ℤ_[p] i,
      (∑ j, ψ ((D.u i).codRestrict B contains (a j)) * ψ (b j)) = 0 →
        ∀ j, MvPolynomial.map PadicInt.toZMod (a j) = 0
  bound : letI := ((D.u i).codRestrict B contains).toAlgebra
    ∀ v : Option J → B, ¬ LinearIndependent (PolyAt ℤ_[p] i) v

theorem DiscData.disc [Finite I] [IsProper π] {D : System (π ≫ generic p) I} {i : I}
    (e : DiscData D i) : Function.Injective (D.u i) ∧ DiscOrder p (D.u i) := by
  let := e.fin
  have := e.nonempty
  have := D.nonempty i
  let τ := (D.u i).codRestrict e.B e.contains
  have hp := p_unit π (D.V i)
  have ht : τ p ≠ 0 := by
    intro h
    have h0 : D.u i p = 0 := congrArg e.B.subtype h
    rw [map_natCast] at h0
    exact hp.ne_zero h0
  have hind : ∀ a : e.J → PolyAt ℤ_[p] i,
      (∑ j, e.ψ (τ (a j)) * e.ψ (e.b j)) = 0 → ∀ j, (p : PolyAt ℤ_[p] i) ∣ a j :=
    fun a h j => (poly_dvd_iff _).mpr (e.indep a h j)
  have h := inj_of_indep (poly_prime p _) τ ht e.ψ e.b hind
  have hi : Function.Injective (D.u i) := fun _ _ ha => h (e.B.subtype_injective ha)
  exact ⟨hi,disc_of_rank (poly_prime p _) _ hi (D.clear i) hp e.B e.contains
    e.dense e.ψ e.surj e.ker e.b hind e.bound⟩

end Projective
end MO364658

namespace MO364658.Projective
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {A : Scheme.{0}} [IsIntegral A] {π : A ⟶ Spec (.of ℚ_[p])}
    {I : Type} [Finite I] {o : Spec (.of ℚ_[p]) ⟶ A}

theorem DiscData.model [IsProper π] [Smooth π] [GeometricallyIntegral π]
    {D : System (π ≫ generic p) I} {i : I} (e : DiscData D i)
    (ev : Γ(A,D.V i) →+* ℚ_[p]) (ho : o = Spec.map (CommRingCat.ofHom ev) ≫ (D.aff i).fromSpec)
    (w : o ≫ π = 𝟙 _) (a : Coords i → ℤ_[p])
    (ha : ∀ j, ev (D.u i (X j)) = algebraMap ℤ_[p] ℚ_[p] (a j)) : HasModel π o := by
  obtain ⟨hi, hd⟩ := e.disc
  obtain ⟨P⟩ := D.projection i hi hd ev ho w a ha
  exact P.model

end MO364658.Projective

namespace MO364658

theorem geoIso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] : GeometricallyIntegral f := by
  constructor
  intro K _ y Z fst snd h
  have h' : IsIso snd := h.isIso_snd_of_isIso
  exact IsIntegral.of_isIso (inv snd)

section
variable {p : ℕ} [Fact p.Prime] {A : Scheme.{0}} (π : A ⟶ Spec (.of ℚ_[p]))
    (o : Spec (.of ℚ_[p]) ⟶ A)

theorem model_of_iso [IsIso π] (h : o ≫ π = 𝟙 _) : HasModel π o := by
  let f := 𝟙 (Spec (.of ℤ_[p]))
  let e := asIso (pullback.snd f (generic p)) ≪≫ (asIso π).symm
  have hnorm : NormalModel (Spec (.of ℤ_[p])) := by
    intro x
    let w := (Spec.stalkIso (.of ℤ_[p]) x).commRingCatIsoToRingEquiv
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv w.symm⟩
  have he : e.hom ≫ π = pullback.snd f (generic p) := by simp [e]
  refine ⟨_, f, hnorm, inferInstance, inferInstance, geoIso _, e, f, he, Category.id_comp _, ?_,
    inv (pullback.snd f (closed p)), ?_, IsIso.inv_hom_id _, ⊤, fun z => trivial, inferInstance⟩
  · rw [← cancel_mono f,Category.assoc,Category.assoc,pullback.condition,
      ← he, Category.assoc e.hom, e.inv_hom_id_assoc,← Category.assoc,h,Category.id_comp]
    simp [f]
  · rw [← cancel_mono f,Category.assoc,pullback.condition,IsIso.inv_hom_id_assoc]
    simp [f]

theorem affine_model [IsProper π] [GeometricallyIntegral π] [IsAffine A]
    (h : o ≫ π = 𝟙 _) : HasModel π o := by
  have : IsIntegral A := GeometricallyIntegral.isIntegral_of_subsingleton π
  let := (isField_of_universallyClosed ℚ_[p] π).toField
  have hl : π ≫ o = 𝟙 _ := by
    apply ext_of_isAffine
    have hi := o.appTop.hom.injective
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply hi
    change ((π ≫ o).appTop ≫ o.appTop) x = ((𝟙 A : A ⟶ A).appTop ≫ o.appTop) x
    rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop,← Category.assoc,h,Category.id_comp,
      Category.comp_id]
  have : IsIso π := ⟨o,hl,h⟩
  exact model_of_iso π o h

end
end MO364658

namespace MO364658.Curve
open Metric Module
variable {K F : Type} [NontriviallyNormedField K] [LocallyCompactSpace K]
    [NormedField F] [NormedAlgebra K F] [IsUltrametricDist F]

theorem best_vector (sc : ∀ x : F, x ≠ 0 → ∃ a : K, ‖a • x‖ = 1)
    (L W : Submodule K F) [FiniteDimensional K W] (hle : W < L) :
    ∃ x ∈ L, ‖x‖ = 1 ∧ ∀ c : K, ∀ y ∈ W, ‖c‖ ≤ ‖c • x + y‖ := by
  obtain ⟨z,hz,hzw⟩ := SetLike.exists_of_lt hle
  have := FiniteDimensional.proper K W
  obtain ⟨w,hw,hm⟩ := (isCompact_closedBall (0 : W) ‖z‖).exists_isMinOn
    ⟨0,by simp⟩ (f := fun y : W => ‖z + (y : F)‖) (by fun_prop)
  have hmin : ∀ y : W, ‖z + w.val‖ ≤ ‖z + (y : F)‖ := by
    intro y
    by_cases hy : y ∈ closedBall (0 : W) ‖z‖
    · exact hm hy
    · have h1 : ‖z + w.val‖ ≤ ‖z‖ := by
        simpa using hm (show (0 : W) ∈ closedBall (0 : W) ‖z‖ by simp)
      have h2 : ‖z‖ < ‖(y : F)‖ := by simpa [Metric.mem_closedBall] using hy
      refine h1.trans ?_
      by_contra! h3
      have he := IsUltrametricDist.norm_add_le_max (z + y.val) (-z)
      rw [add_right_comm,add_neg_cancel,zero_add,norm_neg,max_eq_right h3.le] at he
      exact h2.not_ge he
  have hz' : z + w.val ≠ 0 := fun h => hzw ((eq_neg_of_add_eq_zero_left h).symm ▸ W.neg_mem w.2)
  obtain ⟨a,ha⟩ := sc _ hz'
  refine ⟨a • (z + w.val),L.smul_mem _ (L.add_mem hz (hle.le w.2)),ha,?_⟩
  intro c y hy
  by_cases h : c * a = 0
  · have ha' : a ≠ 0 := by intro hh; simp [hh] at ha
    simp [(mul_eq_zero.mp h).resolve_right ha']
  have h' := hmin ⟨w.val + (c*a)⁻¹ • y, W.add_mem w.2 (W.smul_mem _ hy)⟩
  have he := mul_le_mul_of_nonneg_left h' (norm_nonneg (c*a))
  change ‖c*a‖ * ‖z + w.val‖ ≤ ‖c*a‖ * ‖z + (w.val + (c*a)⁻¹ • y)‖ at he
  rw [← norm_smul,← norm_smul,← add_assoc z w.val,smul_add (c*a) (z + w.val),smul_inv_smul₀ h,
    mul_smul,norm_smul c,ha,mul_one] at he
  exact he

theorem frame (sc : ∀ x : F, x ≠ 0 → ∃ a : K, ‖a • x‖ = 1)
    (L : Submodule K F) (r : ℕ) (hr : r ≤ finrank K L) :
    ∃ u : Fin r → F, (∀ i, u i ∈ L) ∧ (∀ i, ‖u i‖ = 1) ∧
      ∀ (a : Fin r → K) (i : Fin r), ‖a i‖ ≤ ‖∑ j, a j • u j‖ := by
  classical
  induction r with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun _ i => i.elim0⟩
  | succ r ih =>
    obtain ⟨u,hu,hn,ha⟩ := ih (by omega)
    let W := Submodule.span K (Set.range u)
    have : FiniteDimensional K W := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range u))
    have hw : W < L := by
      refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.range_subset_iff.mpr hu)) ?_
      intro h
      have hh : finrank K W ≤ r := (finrank_range_le_card u).trans (by simp)
      rw [h] at hh
      omega
    obtain ⟨x,hx,h1,h2⟩ := best_vector sc L W hw
    refine ⟨Fin.cons x u, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp [hx]
      | succ j => simpa using hu j
    · intro i
      cases i using Fin.cases with
      | zero => simp [h1]
      | succ j => simpa using hn j
    · intro a i
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      let y := ∑ j, a j.succ • u j
      have hy : y ∈ W := W.sum_mem fun j _ =>
        W.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
      have h0 := h2 (a 0) _ hy
      cases i using Fin.cases with
      | zero => exact h0
      | succ j =>
        refine (ha (fun j => a j.succ) j).trans ?_
        have he := IsUltrametricDist.norm_add_le_max (a 0 • x + y) (-(a 0 • x))
        rw [add_right_comm,add_neg_cancel,zero_add,norm_neg,norm_smul,h1,mul_one,max_eq_left h0] at he
        exact he
end MO364658.Curve

namespace MO364658.Curve
open Metric Module Filter Topology
variable {K F : Type} [NontriviallyNormedField K] [LocallyCompactSpace K]
    [NormedField F] [NormedAlgebra K F]

theorem compact_subseq {I : Type} [Fintype I] (W : Submodule K F) [FiniteDimensional K W]
    (T : ℕ → I → F) (hm : ∀ n i, T n i ∈ W) (hn : ∀ n i, ‖T n i‖ ≤ 1) :
    ∃ (t : I → F) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, t i ∈ W) ∧
      ∀ i, Tendsto (fun n => T (φ n) i) atTop (𝓝 (t i)) := by
  let X := fun n i => (⟨T n i,hm n i⟩ : W)
  have := FiniteDimensional.proper K W
  have hh : ∀ n, X n ∈ closedBall (0 : I → W) 1 := by
    intro n
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact hn n
  obtain ⟨t,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hh
  refine ⟨fun i => (t i).val,φ,hφ,fun i => (t i).2,fun i => ?_⟩
  exact (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp ht i)

omit [LocallyCompactSpace K] in
theorem indep_lim {I : Type} [Fintype I] (t : I → F) (a : ℕ → I → F) (b : ℕ → F)
    (ha : ∀ n (c : I → K) i, ‖c i‖ ≤ ‖∑ j, c j • a n j‖) (hb : ∀ n, ‖b n‖ = 1)
    (ht : ∀ i, Tendsto (fun n => a n i * b n) atTop (𝓝 (t i))) :
    LinearIndependent K t := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  have h : Tendsto (fun n => ∑ j, c j • (a n j * b n)) atTop (𝓝 (∑ j, c j • t j)) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.smul (ht j)
  have h1 : ‖c i‖ ≤ ‖∑ j, c j • t j‖ := by
    apply ge_of_tendsto h.norm
    refine Eventually.of_forall fun n => ?_
    simp only [← smul_mul_assoc,← Finset.sum_mul,norm_mul,hb,mul_one]
    exact ha n c i
  rw [hc,norm_zero] at h1
  exact norm_le_zero_iff.mp h1

end MO364658.Curve

namespace MO364658.Curve
open Filter Topology Module
variable {F : Type} [NormedField F]

theorem cross_product {I : Type} [Fintype I]
    (A B : ℕ → I → F) (c t : I × I → F)
    (ht : ∀ i : I × I, Tendsto (fun n => A n i.1 * B n i.2) atTop (𝓝 (t i)))
    (h : ∑ i, c i * t i = 1) :
    Tendsto (fun n : ℕ =>
      (∑ i, c i * (A (n+n+1) i.1 * B n i.2)) *
      (∑ i, c i * (A n i.1 * B (n+n+1) i.2))) atTop (𝓝 1) := by
  let T := fun n (i : I × I) => A n i.1 * B n i.2
  have hswap : ∀ (i j : I × I),
      t (i.1,j.2) * t (j.1,i.2) = t i * t j := by
    intro i j
    apply tendsto_nhds_unique ((ht _).mul (ht _))
    exact ((ht i).mul (ht j)).congr' (Eventually.of_forall (fun n => by dsimp; ring))
  have hs : (∑ i, ∑ j, c i * c j * (t (i.1,j.2) * t (j.1,i.2))) = 1 := by
    calc
      _ = (∑ i, c i * t i) * (∑ j, c j * t j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hswap]
        ring
      _ = 1 := by rw [h,one_mul]
  have hd : Tendsto (fun n : ℕ => n+n+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by simp; omega) tendsto_id
  have he : Tendsto (fun n => ∑ i, ∑ j, c i * c j * (T (n+n+1) (i.1,j.2) * T n (j.1,i.2)))
      atTop (𝓝 (∑ i, ∑ j, c i * c j * (t (i.1,j.2) * t (j.1,i.2)))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact tendsto_const_nhds.mul (((ht (i.1,j.2)).comp hd).mul (ht (j.1,i.2)))
  rw [hs] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp [T]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

variable {K : Type} [NontriviallyNormedField K] [LocallyCompactSpace K] [NormedAlgebra K F]
    [IsUltrametricDist F]

def Generates (R : Subalgebra K F) {I : Type} [Fintype I] (t : I → F) :=
  ∃ c : I → F, (∀ i, c i ∈ R) ∧ ∑ i, c i * t i = 1

theorem compact_cross {r : ℕ}
    (sc : ∀ x : F, x ≠ 0 → ∃ a : K, ‖a • x‖ = 1)
    (W : Submodule K F) [FiniteDimensional K W] (R : Subalgebra K F)
    (U V : ℕ → Submodule K F) (du : ∀ n, r ≤ finrank K (U n)) (dv : ∀ n, r ≤ finrank K (V n))
    (hUV : ∀ n, ∀ a ∈ U n, ∀ b ∈ V n, a * b ∈ W)
    (gen : ∀ t : Fin r × Fin r → F, (∀ i, t i ∈ W) →
      (∀ i j : Fin r × Fin r, t (i.1,j.2) * t (j.1,i.2) = t i * t j) →
      (∀ i, LinearIndependent K (fun j => t (i,j))) →
      (∀ j, LinearIndependent K (fun i => t (i,j))) → Generates R t) :
    ∃ (a b : ℕ → Fin r → F) (φ : ℕ → ℕ) (c : Fin r × Fin r → F), StrictMono φ ∧
      (∀ n i, a n i ∈ U (φ n)) ∧ (∀ n i, b n i ∈ V (φ n)) ∧ (∀ i, c i ∈ R) ∧
      Tendsto (fun n : ℕ =>
        (∑ i, c i * (a (n+n+1) i.1 * b n i.2)) *
        (∑ i, c i * (a n i.1 * b (n+n+1) i.2))) atTop (𝓝 1) := by
  choose A hA ha ha' using fun n => frame sc (U n) r (du n)
  choose B hB hb hb' using fun n => frame sc (V n) r (dv n)
  let T := fun n (i : Fin r × Fin r) => A n i.1 * B n i.2
  obtain ⟨t,φ,hφ,hw,ht⟩ := compact_subseq W T
    (fun n i => hUV n _ (hA n i.1) _ (hB n i.2))
    (fun n i => by simp [T,norm_mul,ha,hb])
  have hswap : ∀ (i j : Fin r × Fin r), t (i.1,j.2) * t (j.1,i.2) = t i * t j := by
    intro i j
    apply tendsto_nhds_unique ((ht _).mul (ht _))
    exact ((ht i).mul (ht j)).congr' (Eventually.of_forall (fun n => by dsimp [T]; ring))
  have hrow : ∀ i, LinearIndependent K (fun j => t (i,j)) := by
    intro i
    refine indep_lim _ (B ∘ φ) (fun n => A (φ n) i) (fun n => hb' _) (fun n => ha _ _) ?_
    intro j
    exact (ht (i,j)).congr' (Eventually.of_forall (fun n => mul_comm _ _))
  have hcol : ∀ j, LinearIndependent K (fun i => t (i,j)) := by
    intro j
    exact indep_lim _ (A ∘ φ) (fun n => B (φ n) j) (fun n => ha' _) (fun n => hb _ _)
      (fun i => ht (i,j))
  obtain ⟨c,hc,he⟩ := gen t hw hswap hrow hcol
  exact ⟨A ∘ φ,B ∘ φ,φ,c,hφ,fun n => hA _,fun n => hB _,hc,cross_product _ _ c t ht he⟩

end MO364658.Curve

namespace MO364658.Curve
open Module
section
variable {R : Type} [CommRing R] [IsDedekindDomain R]

theorem ideal_step {I P : Ideal R} (hi : I ≠ 0) (hp : Prime P) :
    ∃ a ∈ I, a ∉ I * P ∧ I = Ideal.span {a} ⊔ I * P := by
  have ht : I * P < I := Ideal.dvdNotUnit_iff_lt.mp ⟨hi,P,hp.not_isUnit,rfl⟩
  obtain ⟨a,ha,hn⟩ := SetLike.exists_of_lt ht
  refine ⟨a,ha,hn,?_⟩
  let J := Ideal.span {a} ⊔ I * P
  have hj : J ≤ I :=
    sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)) ht.le
  have hj' : I * P < J := lt_of_le_of_ne le_sup_right (fun h =>
    hn (h.symm ▸ (show a ∈ J from (show Ideal.span {a} ≤ J from le_sup_left) (Ideal.mem_span_singleton_self a))))
  obtain ⟨L, he⟩ := Ideal.dvd_iff_le.mpr hj
  obtain ⟨M, hm, hem⟩ := (Ideal.dvdNotUnit_iff_lt.mpr hj').2
  have hpm : P = L * M := mul_left_cancel₀ hi (by rw [hem,he,mul_assoc])
  have hl : IsUnit L := (hp.irreducible.isUnit_or_isUnit hpm).resolve_right hm
  have hl' : L = 1 := by simpa using hl
  exact (show J = I by rw [he,hl',mul_one]).symm

variable (K : Type) [Field K] [Algebra K R]

theorem quotient_mul_prime {I P : Ideal R} (hi : I ≠ 0) (hp : Prime P)
    [FiniteDimensional K (R ⧸ I * P)] :
    finrank K (R ⧸ I * P) = finrank K (R ⧸ I) + finrank K (R ⧸ P) := by
  obtain ⟨a,ha,hn,he⟩ := ideal_step hi hp
  let f : (R ⧸ I * P) →ₗ[K] R ⧸ I := (Ideal.Quotient.factorₐ K Ideal.mul_le_left).toLinearMap
  let g : R →ₗ[K] R ⧸ I * P := (Ideal.Quotient.mkₐ K (I*P)).toLinearMap.comp (LinearMap.mul K R a)
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective Ideal.mul_le_left
  have hfg : LinearMap.range g = LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right y ha)
    · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      intro hx
      have hx' : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
      rw [he] at hx'
      obtain ⟨y,z,hz,h⟩ := Ideal.mem_span_singleton_sup.mp hx'
      exact ⟨y,by
        change Ideal.Quotient.mk _ (a * y) = Ideal.Quotient.mk _ x
        rw [← h,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hz,add_zero,mul_comm a y]⟩
  have hker : LinearMap.ker g = P.restrictScalars K := by
    ext x
    change Ideal.Quotient.mk (I*P) (a*x) = 0 ↔ x ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hx => ?_,fun hx => Ideal.mul_mem_mul ha hx⟩
    have hmax := ((Ideal.prime_iff_isPrime hp.ne_zero).mp hp).isMaximal hp.ne_zero
    by_contra hxp
    obtain ⟨y,z,hz,h⟩ := Ideal.mem_span_singleton_sup.mp
      (show (1 : R) ∈ Ideal.span {x} ⊔ P by
        rw [sup_comm, hmax.1.2 (P ⊔ Ideal.span {x}) (Submodule.lt_sup_iff_notMem.mpr hxp)]
        trivial)
    apply hn
    rw [← mul_one a,← h,mul_add]
    exact (I*P).add_mem (by rw [mul_left_comm]; exact (I*P).mul_mem_left _ hx)
      (Ideal.mul_mem_mul ha hz)
  have e := g.quotKerEquivRange.finrank_eq
  rw [hker,hfg] at e
  have eq := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top] at eq
  rw [← eq,← e]
  rfl
end

section
variable {R : Type} [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra K R]
    (hfin : ∀ I : Ideal R, I ≠ 0 → FiniteDimensional K (R ⧸ I))
include hfin in
theorem quotient_mul {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0) :
    finrank K (R ⧸ I * J) = finrank K (R ⧸ I) + finrank K (R ⧸ J) := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ J hu =>
    have h1 : J = 1 := by simpa using hu
    rw [h1,mul_one]
    have : Subsingleton (R ⧸ (1 : Ideal R)) := by rw [Ideal.one_eq_top]; infer_instance
    have hz : finrank K (R ⧸ (1 : Ideal R)) = 0 := Module.finrank_zero_of_subsingleton
    rw [hz,add_zero]
  | h₃ J P hn hp ih =>
    rw [mul_comm P J] at hj ⊢
    have := hfin _ hj
    have := hfin _ (mul_ne_zero (mul_ne_zero hi hn) hp.ne_zero)
    rw [← mul_assoc,quotient_mul_prime K (mul_ne_zero hi hn) hp,
      quotient_mul_prime K hn hp,ih hn,add_assoc]

omit [IsDedekindDomain R] in
theorem ideal_eq_of_length {I J : Ideal R} [FiniteDimensional K (R ⧸ I)]
    (hle : I ≤ J) (hd : finrank K (R ⧸ I) ≤ finrank K (R ⧸ J)) : I = J := by
  let f := (Ideal.Quotient.factorₐ K hle).toLinearMap
  have hs : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  have := Module.Finite.of_surjective f hs
  have he := le_antisymm hd (LinearMap.finrank_le_finrank_of_surjective hs)
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
  refine hle.antisymm (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (hi ?_))
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
end
end MO364658.Curve

namespace MO364658.Curve
open Module
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

noncomputable def pole (K : Type) [Field K] [Algebra K R] (x : R) :=
  finrank K (R ⧸ Ideal.span {x})

structure Poles (K R : Type) [Field K] [CommRing R] [Algebra K R] where
  g : ℕ
  N : ℕ
  L : ℕ → Submodule K R
  fin : ∀ a, FiniteDimensional K (L a)
  mem : ∀ {x : R}, x ≠ 0 → ∀ a, x ∈ L a ↔ pole K x ≤ a
  stable : ∀ a, N ≤ a → finrank K (L a) + g = a + 1
  finiteQuot : ∀ I : Ideal R, I ≠ 0 → FiniteDimensional K (R ⧸ I)

theorem quotient_rank (W : Submodule K R) [FiniteDimensional K W] (I : Ideal R) :
    finrank K (LinearMap.range (((Ideal.Quotient.mkₐ K I).toLinearMap).domRestrict W)) +
    finrank K (W ⊓ I.restrictScalars K : Submodule K R) = finrank K W := by
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict W
  have e : (LinearMap.ker f).map W.subtype = W ⊓ I.restrictScalars K := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,Ideal.Quotient.eq_zero_iff_mem.mp hy⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨⟨x,hx⟩,Ideal.Quotient.eq_zero_iff_mem.mpr hx',rfl⟩
  rw [← e,Submodule.finrank_map_subtype_eq]
  exact f.finrank_range_add_finrank_ker

namespace Poles
variable [IsDedekindDomain R] (D : Poles K R)

include D in
theorem mul {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    pole K (x * y) = pole K x + pole K y := by
  unfold pole
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact quotient_mul K D.finiteQuot (by simpa using hx) (by simpa using hy)

omit [IsDedekindDomain R] in
theorem mono : Monotone D.L := by
  intro a b hab x hx
  by_cases h : x = 0
  · exact h.symm ▸ (D.L b).zero_mem
  exact (D.mem h b).mpr (((D.mem h a).mp hx).trans hab)

theorem residues {x : R} (hx : x ≠ 0) {a : ℕ} (ha : D.N + pole K x ≤ a) :
    ∀ z : R, ∃ y ∈ D.L a, z - y ∈ Ideal.span {x} := by
  let I : Ideal R := Ideal.span {x}
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (D.L a)
  let m := LinearMap.mul K R x
  have := D.fin (a - pole K x)
  have := D.fin a
  have hf := D.finiteQuot I (by simpa [I] using hx)
  have hle : D.L a ⊓ I.restrictScalars K ≤ (D.L (a - pole K x)).map m := by
    intro y hy
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp (show y ∈ Ideal.span {x} from hy.2)
    refine ⟨z,?_,rfl⟩
    by_cases hz : z = 0
    · rw [hz]; exact Submodule.zero_mem _
    have he := (D.mem (mul_ne_zero hx hz) a).mp hy.1
    rw [D.mul hx hz] at he
    exact (D.mem hz _).mpr (by omega)
  have h1 := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  have h2 := quotient_rank (D.L a) I
  have h3 := D.stable a (by omega)
  have h4 := D.stable (a - pole K x) (by omega)
  have h5 : finrank K (LinearMap.range f) + finrank K (D.L a ⊓ I.restrictScalars K :
      Submodule K R) = finrank K (D.L a) := h2
  have h6 : finrank K (R ⧸ I) = pole K x := rfl
  have htop : LinearMap.range f = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm (by omega))
  intro z
  obtain ⟨y,hy⟩ := (LinearMap.range_eq_top.mp htop) (Ideal.Quotient.mk I z)
  exact ⟨y.val,y.2,Ideal.Quotient.eq.mp hy.symm⟩

end Poles
end MO364658.Curve

namespace MO364658.Curve.Poles
open Module
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [IsDedekindDomain R]
    (D : Poles K R)

theorem length_bound {r a : ℕ} (hr : 2 * D.N + 1 < r) (u : Fin r → R)
    (hi : LinearIndependent K u) (ha : ∀ i, pole K (u i) ≤ a) :
    finrank K (R ⧸ Ideal.span (Set.range u)) + r + D.g ≤ a + 1 := by
  let W := Submodule.span K (Set.range u)
  let I := Ideal.span (Set.range u)
  have hw : W ≤ D.L a := Submodule.span_le.mpr
    (Set.range_subset_iff.mpr (fun i => (D.mem (hi.ne_zero i) a).mpr (ha i)))
  have hI : W ≤ I.restrictScalars K :=
    Submodule.span_le.mpr (fun _ h => Ideal.subset_span h)
  have hw' : finrank K W = r := (finrank_span_eq_card hi).trans (Fintype.card_fin _)
  have := D.fin a
  have := D.fin (2 * D.N)
  have := D.fin (a-D.N)
  have : FiniteDimensional K W := Module.Finite.iff_fg.mpr
    (Submodule.fg_span (Set.finite_range u))
  have hbig : 2 * D.N ≤ a := by
    by_contra! h
    have := Submodule.finrank_mono (hw.trans (D.mono h.le))
    have := D.stable (2 * D.N) (by omega)
    omega
  have he := D.stable a (by omega)
  have hx : W ⊓ D.L (a-D.N) ≠ ⊥ := by
    intro h
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (D.L (a-D.N))
    rw [h,finrank_bot,add_zero] at h1
    have h2 := Submodule.finrank_mono (sup_le hw (D.mono (Nat.sub_le _ D.N)))
    have h3 := D.stable (a-D.N) (by omega)
    omega
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  have hax := (D.mem hx' _).mp hx.2
  have hxi : Ideal.span {x} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hI hx.1))
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (D.L a)
  have hf : LinearMap.range f = ⊤ := by
    refine LinearMap.range_eq_top.mpr ?_
    intro z
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y,hy,hz⟩ := D.residues hx' (a := a) (by omega) z
    exact ⟨⟨y,hy⟩,(Ideal.Quotient.eq.mpr (hxi hz)).symm⟩
  have he' : finrank K (LinearMap.range f) + finrank K (D.L a ⊓ I.restrictScalars K :
      Submodule K R) = finrank K (D.L a) := quotient_rank (D.L a) I
  rw [hf,finrank_top] at he'
  have hdim := Submodule.finrank_mono (le_inf hw hI)
  change finrank K (R ⧸ I) + r + D.g ≤ a + 1
  omega

theorem length_max {r : ℕ} (hr : 2 * D.N + 1 < r) (u : Fin r → R)
    (hi : LinearIndependent K u) :
    ∃ i, finrank K (R ⧸ Ideal.span (Set.range u)) + r + D.g ≤ pole K (u i) + 1 := by
  let i : Fin r := ⟨0,by omega⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => pole K (u k))
    ⟨i,Finset.mem_univ i⟩
  exact ⟨j,D.length_bound hr u hi (fun k => hj k (Finset.mem_univ _))⟩

theorem span_products {r c : ℕ} (hr : 2 * D.N + 1 < r) (hc : c + 1 = r + D.g)
    (u v : Fin r → R) (hu : LinearIndependent K u) (hv : LinearIndependent K v)
    (f : R) (hf : f ≠ 0) (t : Fin r × Fin r → R) (ht : ∀ i, t i ∈ D.L (2*c))
    (he : ∀ i j, u i * v j = f * t (i,j)) :
    Ideal.span (Set.range u) * Ideal.span (Set.range v) = Ideal.span {f} := by
  let I := Ideal.span (Set.range u)
  let J := Ideal.span (Set.range v)
  let z : Fin r := ⟨0,by omega⟩
  have hi : I ≠ 0 := fun h => hu.ne_zero z
    (show u z ∈ (⊥ : Ideal R) from (show I = ⊥ from h) ▸ (show u z ∈ I from Ideal.subset_span ⟨z,rfl⟩))
  have hj : J ≠ 0 := fun h => hv.ne_zero z
    (show v z ∈ (⊥ : Ideal R) from (show J = ⊥ from h) ▸ (show v z ∈ J from Ideal.subset_span ⟨z,rfl⟩))
  have := D.finiteQuot _ (mul_ne_zero hi hj)
  apply ideal_eq_of_length K (I := I * J)
  · unfold I J
    rw [Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨_,he i j⟩
  · obtain ⟨i,hi'⟩ := D.length_max hr u hu
    obtain ⟨j,hj'⟩ := D.length_max hr v hv
    have hn : t (i,j) ≠ 0 := fun h => mul_ne_zero (hu.ne_zero i) (hv.ne_zero j) (by rw [he,h,mul_zero])
    have ht' := (D.mem hn _).mp (ht (i,j))
    have hm := D.mul (hu.ne_zero i) (hv.ne_zero j)
    rw [he, D.mul hf hn] at hm
    rw [quotient_mul K D.finiteQuot hi hj]
    change finrank K (R ⧸ I) + finrank K (R ⧸ J) ≤ pole K f
    unfold I J
    omega
end MO364658.Curve.Poles

namespace MO364658.Curve.Poles
open Module
section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [IsDedekindDomain R]
    (D : Poles K R)

theorem generate {r c : ℕ} (hr : 2 * D.N + 1 < r) (hc : c + 1 = r + D.g)
    (t : Fin r × Fin r → R) (ht : ∀ i, t i ∈ D.L (2*c))
    (he : ∀ i j : Fin r × Fin r, t (i.1,j.2) * t (j.1,i.2) = t i * t j)
    (hrow : ∀ i, LinearIndependent K (fun j => t (i,j)))
    (hcol : ∀ j, LinearIndependent K (fun i => t (i,j))) :
    ∃ b : Fin r × Fin r → R, ∑ k, b k * t k = 1 := by
  let z : Fin r := ⟨0,by omega⟩
  let f := t (z,z)
  let u := fun i => t (i,z)
  let v := fun j => t (z,j)
  have hf : f ≠ 0 := (hrow z).ne_zero z
  have huv : ∀ i j, u i * v j = f * t (i,j) := by
    intro i j
    rw [mul_comm f]
    exact he (i,j) (z,z)
  have hm := D.span_products hr hc u v (hcol z) (hrow z) f hf t ht huv
  have hle : Ideal.span {f} ≤ Ideal.span {f} * Ideal.span (Set.range t) := by
    conv_lhs => rw [← hm,Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨t (i,j),Ideal.subset_span ⟨(i,j),rfl⟩,(huv _ _).symm⟩
  obtain ⟨y,hy,hy'⟩ := Ideal.mem_span_singleton_mul.mp (hle (Ideal.mem_span_singleton_self f))
  have hy1 : y = 1 := mul_left_cancel₀ hf (by rw [hy',mul_one])
  exact Ideal.mem_span_range_iff_exists_fun.mp (hy1 ▸ hy)
end

section
variable {K F : Type} [NontriviallyNormedField K] [LocallyCompactSpace K]
    [NormedField F] [NormedAlgebra K F] [IsUltrametricDist F]
    {R : Subalgebra K F} [IsDedekindDomain R] (D : Poles K R)

theorem match_sections {r c : ℕ} (hr : 2 * D.N + 1 < r) (hc : c + 1 = r + D.g)
    (sc : ∀ x : F, x ≠ 0 → ∃ a : K, ‖a • x‖ = 1)
    (U V : ℕ → Submodule K F) (du : ∀ n, r ≤ finrank K (U n)) (dv : ∀ n, r ≤ finrank K (V n))
    (hUV : ∀ n, ∀ a ∈ U n, ∀ b ∈ V n, ∃ z ∈ D.L (2*c), (z : F) = a * b) :
    ∃ (a b : ℕ → Fin r → F) (φ : ℕ → ℕ) (d : Fin r × Fin r → F), StrictMono φ ∧
      (∀ n i, a n i ∈ U (φ n)) ∧ (∀ n i, b n i ∈ V (φ n)) ∧ (∀ i, d i ∈ R) ∧
      Filter.Tendsto (fun n : ℕ =>
        (∑ i, d i * (a (n+n+1) i.1 * b n i.2)) *
        (∑ i, d i * (a n i.1 * b (n+n+1) i.2))) Filter.atTop (nhds 1) := by
  have := D.fin (2*c)
  let W := (D.L (2*c)).map R.val.toLinearMap
  refine compact_cross sc W R U V du dv hUV ?_
  intro t ht he hrow hcol
  choose s hs ht' using ht
  have ht'' : ∀ i, (s i : F) = t i := ht'
  have he' : ∀ i j : Fin r × Fin r, s (i.1,j.2) * s (j.1,i.2) = s i * s j := by
    intro i j
    apply Subtype.ext
    simp only [Subalgebra.coe_mul,ht'']
    exact he _ _
  have hr' : ∀ i, LinearIndependent K (fun j => s (i,j)) := by
    intro i
    apply LinearIndependent.of_comp R.val.toLinearMap
    change LinearIndependent K (fun j => (s (i,j) : F))
    simp only [ht'']
    exact hrow _
  have hc' : ∀ j, LinearIndependent K (fun i => s (i,j)) := by
    intro j
    apply LinearIndependent.of_comp R.val.toLinearMap
    change LinearIndependent K (fun i => (s (i,j) : F))
    simp only [ht'']
    exact hcol _
  obtain ⟨b,hb⟩ := D.generate hr hc s hs he' hr' hc'
  refine ⟨fun i => b i, fun i => (b i).2, ?_⟩
  have h := congrArg R.val hb
  simpa only [map_sum,map_mul,map_one,Subalgebra.val_apply,ht''] using h
end
end MO364658.Curve.Poles

namespace MO364658.Curve.Poles
open Module
noncomputable section
section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [IsDedekindDomain R]
    (D : Poles K R)

include D in
theorem length_pow {I : Ideal R} (hi : I ≠ 0) (n : ℕ) :
    finrank K (R ⧸ I ^ n) = n * finrank K (R ⧸ I) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul,Ideal.one_eq_top]
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [pow_succ,quotient_mul K D.finiteQuot (pow_ne_zero _ hi) hi,ih,Nat.succ_mul]

include D in
theorem pole_pow {x : R} (hx : x ≠ 0) (n : ℕ) : pole K (x ^ n) = n * pole K x := by
  unfold pole
  rw [← Ideal.span_singleton_pow]
  exact D.length_pow (by simpa using hx) _

include D in
theorem complement {I : Ideal R} (hi : I ≠ 0) :
    ∃ (J : Ideal R) (x : R), J ≠ 0 ∧ x ≠ 0 ∧ I * J = Ideal.span {x} ∧
      pole K x = finrank K (R ⧸ I) + finrank K (R ⧸ J) := by
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show I ≠ ⊥ from hi)
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr hx) : Ideal.span {x} ≤ I)
  have hj : J ≠ 0 := by
    intro hj'
    rw [hj',mul_zero] at hJ
    exact hx' ((Ideal.span_singleton_eq_bot.mp hJ))
  refine ⟨J,x,hj,hx',hJ.symm,?_⟩
  unfold pole
  rw [hJ,quotient_mul K D.finiteQuot hi hj]

theorem many {I : Ideal R} (hi : I ≠ 0) {c : ℕ} (hc : D.N ≤ c) (n : ℕ) :
    c + 1 ≤ finrank K (D.L (n * finrank K (R ⧸ I) + c) ⊓
      (I ^ n).restrictScalars K : Submodule K R) + D.g := by
  let a := n * finrank K (R ⧸ I) + c
  have := D.fin a
  have := D.finiteQuot _ (pow_ne_zero n hi)
  have h := quotient_rank (D.L a) (I ^ n)
  have h' := Submodule.finrank_le (LinearMap.range
    (((Ideal.Quotient.mkₐ K (I ^ n)).toLinearMap).domRestrict (D.L a)))
  rw [D.length_pow hi] at h'
  have hd := D.stable a (by unfold a; omega)
  unfold a at h h' hd
  omega

theorem cancel {I J : Ideal R} {z : R} (hz : z ≠ 0)
    (hij : I * J = Ideal.span {z}) {m n : ℕ} (hm : n ≤ m) {x y : R}
    (hx : x ∈ I ^ m) (hy : y ∈ J ^ n) {a : ℕ}
    (h : x * y ∈ D.L (a + n * pole K z)) :
    ∃ w ∈ I ^ (m - n), w ∈ D.L a ∧ z ^ n * w = x * y := by
  have hxy := Ideal.mul_mem_mul hx hy
  have he : I ^ m * J ^ n = Ideal.span {z ^ n} * I ^ (m-n) := by
    rw [← Ideal.span_singleton_pow,← hij,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le hm]
  rw [he,Ideal.mem_span_singleton_mul] at hxy
  obtain ⟨w,hw,hw'⟩ := hxy
  refine ⟨w,hw,?_,hw'⟩
  by_cases hw0 : w = 0
  · rw [hw0]; exact (D.L _).zero_mem
  rw [← hw'] at h
  have hh := (D.mem (mul_ne_zero (pow_ne_zero _ hz) hw0) _).mp h
  rw [D.mul (pow_ne_zero _ hz) hw0,D.pole_pow hz] at hh
  exact (D.mem hw0 _).mpr (by omega)

theorem mul_mem {a b : ℕ} {x y : R} (hx : x ∈ D.L a) (hy : y ∈ D.L b) :
    x*y ∈ D.L (a+b) := by
  by_cases hx0 : x = 0
  · rw [hx0,zero_mul]; exact Submodule.zero_mem _
  by_cases hy0 : y = 0
  · rw [hy0,mul_zero]; exact Submodule.zero_mem _
  rw [D.mem (mul_ne_zero hx0 hy0),D.mul hx0 hy0]
  exact add_le_add ((D.mem hx0 a).mp hx) ((D.mem hy0 b).mp hy)

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {R : Subalgebra K F} [IsDedekindDomain R] (D : Poles K R)

def space (I : Ideal R) (n a : ℕ) (z : F) : Submodule K F :=
  (D.L a ⊓ (I ^ n).restrictScalars K : Submodule K R).map
    (z⁻¹ • R.val.toLinearMap)

omit [IsDedekindDomain R] in
theorem mem_space {I : Ideal R} {n a : ℕ} {z x : F} :
    x ∈ D.space I n a z ↔ ∃ y ∈ D.L a, y ∈ I ^ n ∧ z⁻¹ * y.val = x := by
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    exact ⟨y,hy,hy',rfl⟩
  · rintro ⟨y,hy,hy',rfl⟩
    exact ⟨y,⟨hy,hy'⟩,rfl⟩

theorem space_dim {I : Ideal R} (hi : I ≠ 0) {c : ℕ} (hc : D.N ≤ c) (n : ℕ)
    {z : F} (hz : z ≠ 0) :
    c+1 ≤ finrank K (D.space I n (n * finrank K (R ⧸ I) + c) z) + D.g := by
  have h : Function.Injective (z⁻¹ • R.val.toLinearMap) := by
    intro x y h
    exact Subtype.ext (mul_left_cancel₀ (inv_ne_zero hz) h)
  unfold space
  rw [← (Submodule.equivMapOfInjective _ h _).finrank_eq]
  exact D.many hi hc n
end
end
end MO364658.Curve.Poles

namespace MO364658.Curve.Poles
open Module
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {R : Subalgebra K F} [IsDedekindDomain R] (D : Poles K R)

theorem mul_space {I J : Ideal R} {z : R} (hz : z ≠ 0)
    (hij : I * J = Ideal.span {z}) {m n : ℕ} (hm : n ≤ m)
    {a b c : ℕ} {x y r s v : F} (hx : x ∈ D.space I m a r) (hy : y ∈ D.space J n b s)
    (hden : r*s = (z : F)^n * v) (hdeg : a+b ≤ c + n * pole K z) :
    x * y ∈ D.space I (m-n) c v := by
  obtain ⟨u,hu,hu',rfl⟩ := D.mem_space.mp hx
  obtain ⟨w,hw,hw',rfl⟩ := D.mem_space.mp hy
  obtain ⟨q,hq,hq',he⟩ := D.cancel hz hij hm hu' hw' (D.mono hdeg (D.mul_mem hu hw))
  refine D.mem_space.mpr ⟨q,hq',hq,?_⟩
  have hz' : (z : F) ≠ 0 := fun h => hz (Subtype.ext h)
  have he' : (z : F)^n * q.val = u.val * w.val := by
    simpa only [Subalgebra.coe_mul,Subalgebra.coe_pow] using congrArg Subtype.val he
  calc
    _ = (r*s)⁻¹ * (u.val*w.val) := by
      rw [hden,← he',mul_inv_rev,← mul_assoc, mul_assoc v⁻¹, inv_mul_cancel₀ (pow_ne_zero _ hz'),
        mul_one]
    _ = _ := by rw [mul_inv_rev]; ring

theorem coeff {I : Ideal R} {m a b : ℕ} {x r : F} (hx : x ∈ D.space I m a r)
    (d : R) (h : a + pole K d ≤ b) :
    (d : F) * x ∈ D.space I m b r := by
  obtain ⟨u,hu,hu',rfl⟩ := D.mem_space.mp hx
  by_cases hd : d = 0
  · rw [hd,Subalgebra.coe_zero,zero_mul]
    exact Submodule.zero_mem _
  refine D.mem_space.mpr ⟨u*d,D.mono h (D.mul_mem hu ((D.mem hd _).mpr le_rfl)),
    (I^m).mul_mem_right d hu',?_⟩
  rw [Subalgebra.coe_mul]
  ring

omit [IsDedekindDomain R] in
theorem unscaled {I : Ideal R} {n a : ℕ} {x : F} (hx : x ∈ D.space I n a 1) :
    ∃ y ∈ D.L a, y ∈ I ^ n ∧ y.val = x := by
  simpa only [D.mem_space,inv_one,one_mul] using hx

omit [IsDedekindDomain R] in
theorem collect {I : Ideal R} {m : ℕ} {ι : Type} [Fintype ι] {a : ℕ}
    {x : ι → F} (hx : ∀ i, x i ∈ D.space I m a 1) (d : ι → F) (hd : ∀ i, d i ∈ R) :
    ∃ y ∈ I ^ m, (y : F) = ∑ i, d i * x i := by
  choose y _ hy he using fun i => D.unscaled (hx i)
  let c : ι → R := fun i => ⟨d i,hd i⟩
  refine ⟨∑ i, c i * y i,(I^m).sum_mem (fun i _ => (I^m).mul_mem_left _ (hy i)),?_⟩
  change R.val (∑ i, c i * y i) = _
  rw [map_sum]
  simp only [Subalgebra.val_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [Subalgebra.coe_mul,he])
end MO364658.Curve.Poles

namespace MO364658.Curve.Poles
open Module Filter Topology
variable {K F : Type} [NontriviallyNormedField K] [LocallyCompactSpace K]
    [NormedField F] [NormedAlgebra K F] [IsUltrametricDist F]
    {R : Subalgebra K F} [IsDedekindDomain R] (D : Poles K R)

set_option maxHeartbeats 800000 in
theorem concentrate (sc : ∀ x : F, x ≠ 0 → ∃ a : K, ‖a • x‖ = 1)
    {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0) (hpos : 0 < finrank K (R ⧸ I))
    {z : R} (hz : z ≠ 0) (hij : I * J = Ideal.span {z}) (k : ℕ) :
    ∃ h : ℕ, k ≤ h ∧ ∃ f ∈ D.space J h (h * pole K z) ((z : F) ^ h),
      ∃ g ∈ I ^ h, ‖f * g.val - 1‖ < 1 := by
  classical
  let i := finrank K (R ⧸ I)
  let j := finrank K (R ⧸ J)
  let r := 2 * D.N + 2
  let c := 2 * D.N + 1 + D.g
  have hdeg : pole K z = i + j := by
    unfold pole
    rw [← hij,quotient_mul K D.finiteQuot hi hj]
  have hc : D.N ≤ c := by unfold c; omega
  have hz' : (z : F) ≠ 0 := fun h => hz (Subtype.ext h)
  let U := fun n => D.space J n (n*j+c) ((z : F)^n)
  let V := fun n => D.space I n (n*i+c) 1
  have hrc : c + 1 = r + D.g := by unfold c r; omega
  have du : ∀ n, r ≤ finrank K (U n) := by
    intro n
    have h : c+1 ≤ finrank K (U n) + D.g := D.space_dim hj hc n (pow_ne_zero _ hz')
    omega
  have dv : ∀ n, r ≤ finrank K (V n) := by
    intro n
    have h : c+1 ≤ finrank K (V n) + D.g := D.space_dim hi hc n one_ne_zero
    omega
  have hx : ∀ n, ∀ a ∈ U n, ∀ b ∈ V n, ∃ w ∈ D.L (2*c), (w : F) = a * b := by
    intro n a ha b hb
    have he : a*b ∈ D.space J (n-n) (2*c) 1 :=
      D.mul_space hz ((mul_comm J I).trans hij) le_rfl ha hb rfl
        (by rw [hdeg]; exact le_of_eq (by ring))
    obtain ⟨w,hw,_,hw'⟩ := D.unscaled he
    exact ⟨w,hw,hw'⟩
  obtain ⟨a,b,φ,d,hφ,ha,hb,hd,ht⟩ := D.match_sections (by unfold r; omega) hrc sc U V du dv hx
  let q := fun l => (⟨d l,hd l⟩ : R)
  let B := ∑ l, pole K (q l)
  have hh := ht.eventually (Metric.ball_mem_nhds (1 : F) zero_lt_one)
  obtain ⟨n,hn,hx'⟩ := ((eventually_ge_atTop (k + B + 2*c)).and hh).exists
  let m := φ (n+n+1)
  let l := φ n
  let h := m-l
  have hφ' : n+1+l ≤ m := by
    convert hφ.add_le_nat (n+1) n using 1
    unfold m
    congr 1
    omega
  have hml : l ≤ m := by omega
  have he : m = h+l := (Nat.sub_add_cancel hml).symm
  have hn' : n ≤ h := by unfold h; omega
  have hr : ∀ u : Fin r × Fin r, b (n+n+1) u.2 * a n u.1 ∈ D.space I h (h*i+2*c) 1 := by
    intro u
    refine D.mul_space hz hij hml (hb _ _) (ha _ _) ?_ ?_
    · simp [l]
    · change m*i+c+(l*j+c) ≤ h*i+2*c + l*pole K z
      rw [hdeg,he]
      exact le_of_eq (by ring)
  obtain ⟨g,hg,hg'⟩ := D.collect hr d hd
  let f := ∑ u, d u * (a (n+n+1) u.1 * b n u.2)
  refine ⟨h,by omega,f,?_,g,hg,?_⟩
  · refine Submodule.sum_mem _ fun u _ => ?_
    have hm : a (n+n+1) u.1 * b n u.2 ∈ D.space J h (h*j+2*c) ((z : F) ^ h) := by
      refine D.mul_space hz ((mul_comm J I).trans hij) hml (ha _ _) (hb _ _) ?_ ?_
      · change (z : F)^m * 1 = (z : F)^l * (z : F)^h
        rw [he,pow_add,mul_one,mul_comm]
      · change m*j+c+(l*i+c) ≤ h*j+2*c + l*pole K z
        rw [hdeg,he]
        exact le_of_eq (by ring)
    refine D.coeff hm (q u) ?_
    have hu : pole K (q u) ≤ B :=
      Finset.single_le_sum (f := fun l => pole K (q l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have hi' : h ≤ h*i := Nat.le_mul_of_pos_right h hpos
    rw [hdeg,Nat.mul_add h i j]
    omega
  · have hg'' : g.val = ∑ u, d u * (a n u.1 * b (n+n+1) u.2) := by
      rw [hg']
      exact Finset.sum_congr rfl fun u _ => by rw [mul_comm (b _ _)]
    rw [hg'']
    rw [dist_eq_norm] at hx'
    exact hx'

end MO364658.Curve.Poles

namespace MO364658.Curve
open Polynomial Module

structure Reduction (K F k E : Type) [NontriviallyNormedField K] [NormedField F]
    [NormedAlgebra K F] [Field k] [Field E] where
  O : Subring F
  mem : ∀ x : F, x ∈ O ↔ ‖x‖ ≤ 1
  ρ : O →+* E
  ker : ∀ x : O, ρ x = 0 ↔ ‖(x : F)‖ < 1
  u : k[X] →+* E
  inj : Function.Injective u
  lift : ∀ a : k, ∃ (c : K) (d : O), algebraMap K F c = d.val ∧ ρ d = u (C a)
  scale : ∀ x : F, x ≠ 0 → ∃ a : K, ‖a • x‖ = 1

namespace Reduction
variable {K F k E : Type} [NontriviallyNormedField K] [NormedField F] [NormedAlgebra K F]
    [Field k] [Field E] (G : Reduction K F k E)

theorem unit_norm {x : G.O} (h : G.ρ x ≠ 0) : ‖x.val‖ = 1 :=
  ((G.mem _).mp x.2).antisymm (le_of_not_gt (mt (G.ker x).mpr h))

theorem degree_bound {r : ℕ} (x : Fin r → G.O)
    (h : ∀ (a : Fin r → K) i, ‖a i‖ ≤ ‖∑ j, a j • (x j).val‖)
    (b : ℕ) (hx : ∀ i, ∃ P : k[X], P.natDegree ≤ b ∧ G.ρ (x i) = G.u P) :
    r ≤ b+1 := by
  choose P hP he using hx
  have hi : LinearIndependent k P := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a ha i
    choose c d hc hd using fun i => G.lift (a i)
    have h0 : G.ρ (∑ j, d j * x j) = 0 := by
      rw [map_sum]
      have he' := congrArg G.u ha
      simp only [smul_eq_C_mul,map_sum,map_mul,map_zero] at he'
      simp only [map_mul,hd,he]
      exact he'
    have hn := (G.ker _).mp h0
    have hsum : (∑ j, d j * x j : G.O).val = ∑ j, c j • (x j).val := by
      change G.O.subtype (∑ j, d j * x j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def,hc]
      rfl
    rw [hsum] at hn
    have hd0 : G.ρ (d i) = 0 := (G.ker _).mpr (by
      rw [← hc,norm_algebraMap,norm_one,mul_one]
      exact (h c i).trans_lt hn)
    exact C_injective (G.inj (by rw [hd,← map_zero G.u] at hd0; simpa only [map_zero] using hd0))
  let V := degreeLT k (b+1)
  have hv : ∀ i, P i ∈ V := fun i =>
    mem_degreeLT.mpr ((degree_le_natDegree).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_iff.mpr (hP i))))
  let Q := fun i => (⟨P i,hv i⟩ : V)
  have hq : LinearIndependent k Q := LinearIndependent.of_comp V.subtype hi
  have hq' := hq.fintype_card_le_finrank
  rw [Fintype.card_fin,finrank_eq_card_basis (degreeLT.basis k (b+1)),Fintype.card_fin] at hq'
  exact hq'

theorem restrict_degree (P Q : k[X]) (a : E) (h : G.u Q = G.u P * a)
    (ha : ∃ (S : k[X]) (l : ℕ), S.natDegree ≤ l ∧ a * G.u X ^ l = G.u S) :
    Q.natDegree ≤ P.natDegree := by
  obtain ⟨S,l,hl,he⟩ := ha
  have h' : Q * X^l = P * S := G.inj (by rw [map_mul,map_pow,h,mul_assoc,he,map_mul])
  by_cases h0 : Q = 0
  · simp [h0]
  have hh := natDegree_mul_le (p := P) (q := S)
  rw [← h',natDegree_mul h0 (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hh
  omega

end Reduction
end MO364658.Curve

namespace MO364658.Curve
open Module Polynomial
namespace Poles
section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
    [IsDedekindDomain R] (D : Poles K R)

noncomputable def sections (J : Ideal R) (z : R) (h : ℕ) : Submodule K F :=
  D.space J h (h * pole K z) ((z : F) ^ h)

theorem sections_dim {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0)
    {z : R} (hz : z ≠ 0) (hij : I * J = Ideal.span {z}) {n : ℕ}
    (hn : D.N ≤ n * finrank K (R ⧸ I)) :
    n * finrank K (R ⧸ I) + 1 ≤ finrank K (D.sections J z n) + D.g := by
  have hz' : (z : F) ≠ 0 := fun h => hz (Subtype.ext h)
  have h := D.space_dim hj hn n (pow_ne_zero n hz')
  unfold sections pole
  rw [← hij, quotient_mul K D.finiteQuot hi hj,mul_add,add_comm (n*finrank K (R ⧸ I)) (n*finrank K (R ⧸ J))]
  exact h

omit [IsDedekindDomain R] in
theorem sections_mul {I J : Ideal R} {z : R} (hz : z ≠ 0) (hij : I * J = Ideal.span {z})
    {n : ℕ} {x : F} (hx : x ∈ D.sections J z n) {g : R} (hg : g ∈ I ^ n) :
    x * g.val ∈ R := by
  obtain ⟨y,_,hy,rfl⟩ := D.mem_space.mp hx
  have h := Ideal.mul_mem_mul hg hy
  rw [← mul_pow,hij,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  obtain ⟨a,ha⟩ := h
  have hz' : (z : F) ≠ 0 := fun h => hz (Subtype.ext h)
  have h' : g.val * y.val = (z : F)^n * a.val := by
    simpa only [Subalgebra.coe_mul,Subalgebra.coe_pow] using congrArg Subtype.val ha
  rw [mul_assoc,mul_comm y.val,h',inv_mul_cancel_left₀ (pow_ne_zero _ hz')]
  exact a.2
end

section
variable {K F k E : Type} [NontriviallyNormedField K] [LocallyCompactSpace K]
    [NormedField F] [NormedAlgebra K F] [IsUltrametricDist F] [Field k] [Field E]
    {R : Subalgebra K F} [IsDedekindDomain R] (D : Poles K R) (G : Reduction K F k E)

omit [LocallyCompactSpace K] [IsDedekindDomain R] in
theorem scale_pair {U : Submodule K F} {I : Ideal R} {f : F} (hf : f ∈ U)
    {g : R} (hg : g ∈ I) (h : ‖f * g.val - 1‖ < 1) :
    ∃ (a b : G.O) (y : R), a.val ∈ U ∧ y ∈ I ∧ b.val = y.val ∧ G.ρ a * G.ρ b = 1 := by
  have h1 : ‖f * g.val‖ = 1 := by
    apply le_antisymm
    · have hh := IsUltrametricDist.norm_add_le_max (f*g.val - 1) 1
      rwa [sub_add_cancel,norm_one,max_eq_right h.le] at hh
    · have hh := IsUltrametricDist.norm_add_le_max (f*g.val) (-(f*g.val-1))
      rw [ show f*g.val + -(f*g.val-1) = 1 by ring,norm_one,norm_neg] at hh
      exact (le_max_iff.mp hh).resolve_right h.not_ge
  have hf' : f ≠ 0 := by intro he; simp [he] at h1
  obtain ⟨c,hc⟩ := G.scale f hf'
  have hc' : c ≠ 0 := by intro he; simp [he] at hc
  let y := c⁻¹ • g
  have he : (c • f) * y.val = f*g.val := by
    change (c • f) * (c⁻¹ • g.val) = _
    rw [smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ hc']
  have hy : ‖y.val‖ = 1 := by rw [← he,norm_mul,hc,one_mul] at h1; exact h1
  let a : G.O := ⟨c • f,(G.mem _).mpr hc.le⟩
  let b : G.O := ⟨y.val,(G.mem _).mpr hy.le⟩
  refine ⟨a,b,y,U.smul_mem _ hf,(I.restrictScalars K).smul_mem _ hg,rfl,?_⟩
  have h0 : G.ρ (a*b-1) = 0 := (G.ker _).mpr (by
    change ‖(c • f) * y.val - 1‖ < 1
    rwa [he])
  rwa [map_sub,map_mul,map_one,sub_eq_zero] at h0
end
end Poles
end MO364658.Curve

namespace MO364658.Curve.Poles
open Module Polynomial
variable {K F k E : Type} [NontriviallyNormedField K] [LocallyCompactSpace K]
    [NormedField F] [NormedAlgebra K F] [IsUltrametricDist F] [Field k] [Field E]
    {R : Subalgebra K F} [IsDedekindDomain R] (D : Poles K R) (G : Reduction K F k E)

omit [IsDedekindDomain R] in
theorem reduced_section_bound {I J : Ideal R} {z : R} (hz : z ≠ 0) (hij : I * J = Ideal.span {z})
    (hneg : ∀ x : G.O, x.val ∈ R →
      ∃ (S : k[X]) (l : ℕ), S.natDegree ≤ l ∧ G.ρ x * G.u X ^ l = G.u S)
    (hpos : ∀ n, ∀ x : G.O, x.val ∈ D.sections J z n → ∃ P : k[X], G.ρ x = G.u P)
    {h : ℕ} (P : k[X]) (b : G.O) (y : R) (hy : y ∈ I ^ h) (hb : b.val = y.val)
    (he : G.u P * G.ρ b = 1) (a : ℕ) :
    finrank K (D.sections J z (h*a)) ≤ a * P.natDegree + 1 := by
  let L := D.sections J z (h*a)
  let r := finrank K L
  obtain ⟨v,hv,hn,hi⟩ := frame G.scale L r le_rfl
  let x : Fin r → G.O := fun i => ⟨v i,(G.mem _).mpr (hn i).le⟩
  refine G.degree_bound x hi _ ?_
  intro i
  obtain ⟨Q,hQ⟩ := hpos (h*a) (x i) (hv i)
  refine ⟨Q,?_,hQ⟩
  have hy' : y^a ∈ I^(h*a) := by rw [pow_mul]; exact Ideal.pow_mem_pow hy _
  have hm : (x i * b^a).val ∈ R := by
    change (x i).val * b.val ^ a ∈ R
    rw [hb,← Subalgebra.coe_pow]
    exact D.sections_mul hz hij (hv i) hy'
  have he' : G.u Q = G.u (P ^ a) * G.ρ (x i * b^a) := by
    rw [map_pow,map_mul,map_pow,mul_left_comm,← mul_pow,he,one_pow,mul_one,hQ]
  have hh := G.restrict_degree _ _ _ he' (hneg _ hm)
  rwa [natDegree_pow] at hh

set_option maxHeartbeats 800000 in
theorem high_degree {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0)
    (hd : 0 < finrank K (R ⧸ I)) {z : R} (hz : z ≠ 0) (hij : I * J = Ideal.span {z})
    (hneg : ∀ x : G.O, x.val ∈ R →
      ∃ (S : k[X]) (l : ℕ), S.natDegree ≤ l ∧ G.ρ x * G.u X ^ l = G.u S)
    (hpos : ∀ n, ∀ x : G.O, x.val ∈ D.sections J z n → ∃ P : k[X], G.ρ x = G.u P)
    (k₀ : ℕ) :
    ∃ h : ℕ, k₀ ≤ h ∧ 0 < h ∧ ∃ x : G.O, x.val ∈ D.sections J z h ∧
      ∃ P : k[X], G.ρ x = G.u P ∧ h * finrank K (R ⧸ I) ≤ P.natDegree := by
  obtain ⟨h,hh,f,hf,g,hg,he⟩ := D.concentrate G.scale hi hj hd hz hij (k₀+D.N+1)
  obtain ⟨a,b,y,ha,hy,hb,hab⟩ := scale_pair G (U := D.sections J z h) hf hg he
  obtain ⟨P,hP⟩ := hpos h a ha
  rw [hP] at hab
  refine ⟨h,by omega,by omega,a,ha,P,hP,?_⟩
  let m := D.g+1
  let d := finrank K (R ⧸ I)
  have hn : D.N ≤ h*m*d := (show D.N ≤ h by omega).trans
    ((Nat.le_mul_of_pos_right _ (by unfold m; omega)).trans (Nat.le_mul_of_pos_right _ hd))
  have h1 := D.sections_dim hi hj hz hij (n := h*m) hn
  have h2 := D.reduced_section_bound G hz hij hneg hpos P b y hy hb hab m
  change h*m*d + 1 ≤ _ at h1
  rw [mul_right_comm, mul_comm _ m] at h1
  by_contra! hlt
  have h3 : m * (P.natDegree + 1) ≤ m * (h*d) := Nat.mul_le_mul_left _ hlt
  rw [mul_add,mul_one] at h3
  unfold m at *
  omega

end MO364658.Curve.Poles

namespace MO364658.Tube
section
variable {P B : Type} [CommRing P] [CommRing B] (u : P →+* B) (L : Ideal B)

def approx (u : P →+* B) (L : Ideal B) (x : B) := ∃ a, x - u a ∈ L

theorem approx_add {x y : B} (hx : approx u L x) (hy : approx u L y) :
    approx u L (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [map_add,add_sub_add_comm]; exact L.add_mem ha hb⟩

theorem approx_mul {x y : B} (hx : approx u L x) (hy : approx u L y) :
    approx u L (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*b,?_⟩
  rw [map_mul,show x*y-u a*u b = (x-u a)*y+u a*(y-u b) by ring]
  exact L.add_mem (L.mul_mem_right _ ha) (L.mul_mem_left _ hb)

theorem approx_closure {s : Set B} (h : Subring.closure (Set.range u ∪ s) = ⊤)
    (hs : ∀ x ∈ s, x ∈ L) (x : B) : approx u L x := by
  have hx : x ∈ Subring.closure (Set.range u ∪ s) := by rw [h]; trivial
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨z,rfl⟩ | hy
    · exact ⟨z,by rw [sub_self]; exact L.zero_mem⟩
    · exact ⟨0,by rw [map_zero,sub_zero]; exact hs _ hy⟩
  | zero => exact ⟨0,by rw [map_zero,sub_self]; exact L.zero_mem⟩
  | one => exact ⟨1,by rw [map_one,sub_self]; exact L.zero_mem⟩
  | neg y _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨-a,by rw [map_neg,← neg_sub']; exact L.neg_mem ha⟩
  | add _ _ _ _ h1 h2 => exact approx_add _ _ h1 h2
  | mul _ _ _ _ h1 h2 => exact approx_mul _ _ h1 h2

theorem approx_power (h : ∀ x : B, approx u (L^2) x) (n : ℕ) :
    ∀ x ∈ L ^ n, approx u (L ^ (n+1)) x := by
  induction n with
  | zero =>
    intro x _
    obtain ⟨a,ha⟩ := h x
    exact ⟨a, Ideal.pow_le_pow_right (by decide : 0+1 ≤ 2) ha⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ (fun _ _ => approx_add _ _)
    intro y hy z hz
    obtain ⟨a,ha⟩ := ih y hy
    obtain ⟨b,hb⟩ := h z
    have ha' : u a ∈ L ^ n := by
      rw [← sub_sub_cancel y (u a)]
      exact (L^n).sub_mem hy (Ideal.pow_le_pow_right (Nat.le_succ _) ha)
    refine ⟨a*b,?_⟩
    rw [map_mul,show y*z-u a*u b = (y-u a)*z+u a*(z-u b) by ring]
    apply Ideal.add_mem
    · rw [pow_succ _ (n+1)]
      exact Ideal.mul_mem_mul ha hz
    · rw [show n+1+1 = n+2 by omega,pow_add]
      exact Ideal.mul_mem_mul ha' hb

theorem approx_all (h : ∀ x : B, approx u (L^2) x) (n : ℕ) (x : B) :
    approx u (L^n) x := by
  induction n with
  | zero => exact ⟨0,by rw [pow_zero,Ideal.one_eq_top]; trivial⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := approx_power u L h n _ ha
    exact ⟨a+b,by rw [map_add,← sub_sub]; exact hb⟩

theorem from_approx {T : Type} [CommRing T] (v : P →+* T) (hv : Function.Surjective v)
    (hs : ∀ x : B, approx u L x) (hk : ∀ a, u a ∈ L ↔ v a = 0) :
    ∃ φ : B →+* T, Function.Surjective φ ∧ RingHom.ker φ = L ∧ φ.comp u = v := by
  let f := (Ideal.Quotient.mk L).comp u
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,ha⟩ := hs x
    exact ⟨a,(Ideal.Quotient.eq.mpr ha).symm⟩
  have hk' : RingHom.ker f ≤ RingHom.ker v := fun a ha =>
    (hk a).mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  let q := RingHom.liftOfSurjective f hf ⟨v,hk'⟩
  have hq : q.comp f = v := RingHom.liftOfSurjective_comp f hf ⟨v,hk'⟩
  let φ := q.comp (Ideal.Quotient.mk L)
  have he : φ.comp u = v := hq
  refine ⟨φ,fun t => ?_,?_,he⟩
  · obtain ⟨a,rfl⟩ := hv t
    exact ⟨u a,RingHom.congr_fun he _⟩
  · ext x
    obtain ⟨a,ha⟩ := hs x
    have h : Ideal.Quotient.mk L x = Ideal.Quotient.mk L (u a) := Ideal.Quotient.eq.mpr ha
    rw [RingHom.mem_ker,← Ideal.Quotient.eq_zero_iff_mem]
    change q (Ideal.Quotient.mk L x) = _ ↔ _
    rw [h,Ideal.Quotient.eq_zero_iff_mem, hk]
    exact iff_of_eq (congrArg (· = 0) (RingHom.congr_fun he a))

end
end MO364658.Tube

namespace MO364658.Tube
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {I B : Type} [CommRing B]

def JetCondition (u : MvPolynomial I ℤ_[p] →+* B) (L : Ideal B) :=
  ∀ (n : ℕ) a, u a ∈ L ^ n →
    MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) a ∈ (idealOfVars I ℚ_[p]) ^ n

theorem reduced_poly (u : MvPolynomial I ℤ_[p] →+* B) (L : Ideal B)
    (hj : JetCondition u L) (hgen : ∀ x : B, approx u (L^2) x)
    (hs : ∀ x : B, approx u (Ideal.span {(p : B)}) x) :
    ∃ φ : B →+* MvPolynomial I (ZMod p), Function.Surjective φ ∧
      RingHom.ker φ = Ideal.span {(p : B)} ∧ φ.comp u = MvPolynomial.map PadicInt.toZMod := by
  refine from_approx u _ _ (MvPolynomial.map_surjective _ (ZMod.ringHom_surjective _)) hs ?_
  intro a
  rw [Ideal.mem_span_singleton,← Projective.poly_dvd_iff]
  constructor
  · rintro ⟨x,hx⟩
    rw [Projective.poly_dvd_iff]
    ext m
    let n := Finsupp.degree m + 1
    obtain ⟨b,hb⟩ := approx_all u L hgen n x
    have h : u (a - p * b) ∈ L^n := by
      rw [map_sub,map_mul,map_natCast,hx,← mul_sub]
      exact (L^n).mul_mem_left _ hb
    have h0 := (mem_pow_idealOfVars_iff' _ _).mp (hj _ _ h) m (by unfold n; omega)
    rw [coeff_map] at h0
    have h1 := (map_eq_zero_iff _ (show Function.Injective (algebraMap ℤ_[p] ℚ_[p]) from
      IsFractionRing.injective _ _)).mp h0
    have h2 := congrArg (PadicInt.toZMod (p := p)) h1
    rw [← coeff_map, map_sub, map_mul, map_natCast, CharP.cast_eq_zero _ p, zero_mul, sub_zero, map_zero] at h2
    rwa [coeff_zero]
  · rintro ⟨b,rfl⟩
    exact ⟨u b,by rw [map_mul,map_natCast]⟩
end MO364658.Tube

namespace MO364658.Tube
open MvPolynomial
section
variable {P T B : Type} [CommRing P] [CommRing T] [CommRing B] [Algebra P T]
    [Algebra.FormallySmooth P T]

theorem smooth_contract (V : Ideal P) (f : T →ₐ[P] P ⧸ V) (g : B →+* T) (L : Ideal B)
    (hl : ∀ x ∈ L, f (g x) = 0) (n : ℕ) {b : B} (hb : b ∈ L ^ n) (a : P)
    (h : g b = algebraMap P T a) : a ∈ V ^ n := by
  cases n with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n =>
    have hh : V ^ (n+1) ≤ V := Ideal.pow_le_self (by omega)
    let q := Ideal.Quotient.factorₐ P hh
    have hs : Function.Surjective q := Ideal.Quotient.factor_surjective hh
    have he : RingHom.ker q.toRingHom ^ (n+1) = 0 := by
      change RingHom.ker (Ideal.Quotient.factor hh) ^ (n+1) = 0
      rw [Ideal.Quotient.factor_ker,← Ideal.map_pow,Ideal.map_quotient_self]
      rfl
    let u := Algebra.FormallySmooth.liftOfSurjective f q hs ⟨_,he⟩
    let v := u.toRingHom.comp g
    have hv : L.map v ≤ RingHom.ker q.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change q (u (g x)) = 0
      exact (Algebra.FormallySmooth.liftOfSurjective_apply f q hs ⟨_,he⟩ (g x)).trans (hl x hx)
    have hv' : (L ^ (n+1)).map v ≤ 0 := by
      rw [Ideal.map_pow,← he]
      exact pow_le_pow_left' hv _
    have h0 : u (g b) = 0 := hv' (Ideal.mem_map_of_mem v hb)
    rw [h,AlgHom.commutes] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
end

theorem jet_of_smooth {p : ℕ} [Fact p.Prime] {I B T : Type}
    [CommRing B] [CommRing T] [Algebra (MvPolynomial I ℚ_[p]) T]
    [Algebra.FormallySmooth (MvPolynomial I ℚ_[p]) T]
    (u : MvPolynomial I ℤ_[p] →+* B) (L : Ideal B)
    (f : T →ₐ[MvPolynomial I ℚ_[p]] MvPolynomial I ℚ_[p] ⧸ idealOfVars I ℚ_[p])
    (g : B →+* T) (hl : ∀ x ∈ L, f (g x) = 0)
    (hu : ∀ a, g (u a) = algebraMap (MvPolynomial I ℚ_[p]) T
      (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) a)) :
    JetCondition u L := fun n a ha => smooth_contract _ f g L hl n ha _ (hu a)

end MO364658.Tube

namespace MO364658.Tube
open Filter
section
variable {S K : Type} [CommRing S] [CommRing K] (ev : S →+* K) (p : ℕ)

def DenseAt (p : ℕ) (C : Subring S) := ∀ x : S, ∃ n : ℕ, (p : S)^n * x ∈ C

theorem DenseAt.eventual {C : Subring S} {p : ℕ} (h : DenseAt p C) (x : S) :
    ∀ᶠ n : ℕ in atTop, (p : S)^n * x ∈ C := by
  obtain ⟨n,hn⟩ := h x
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm,pow_add,mul_assoc]
  exact C.mul_mem (C.pow_mem (natCast_mem C _) _) hn

def centre (ev : S →+* K) (C : Subring S) := RingHom.ker (ev.comp C.subtype)

theorem dense_power {C : Subring S} (hc : DenseAt p C) {x : S}
    (hx : x ∈ RingHom.ker ev ^ 2) :
    ∀ᶠ n : ℕ in atTop, ∃ y ∈ centre ev C ^ 2, y.val = (p : S)^n * x := by
  rw [sq] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro x hx y hy
    obtain ⟨a,ha⟩ := hc x
    filter_upwards [eventually_ge_atTop a,(tendsto_sub_atTop_nat a).eventually (hc.eventual y)]
      with n hn hy'
    let u : C := ⟨_,ha⟩
    let v : C := ⟨(p : S)^(n-a)*y,hy'⟩
    have hu : u ∈ centre ev C := by
      change ev ((p : S)^a*x) = 0
      rw [map_mul,show ev x = 0 from hx,mul_zero]
    have hv : v ∈ centre ev C := by
      change ev ((p : S)^(n-a)*y) = 0
      rw [map_mul,show ev y = 0 from hy,mul_zero]
    refine ⟨u*v,by rw [sq]; exact Ideal.mul_mem_mul hu hv,?_⟩
    change (p : S)^a*x*((p : S)^(n-a)*y) = _
    rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hn]
  · intro x y hx hy
    filter_upwards [hx,hy] with n hn hm
    obtain ⟨u,hu,he⟩ := hn
    obtain ⟨v,hv,hf⟩ := hm
    exact ⟨u+v,(centre ev C ^ 2).add_mem hu hv,by rw [Subring.coe_add,he,hf,mul_add]⟩

theorem centre_generated {C : Subring S} (A : Subring S) (s : Set S)
    (hgen : C = Subring.closure ((A : Set S) ∪ s))
    (hinj : Function.Injective (ev.comp A.subtype))
    (hz : ∀ x ∈ s, ev x = 0) :
    centre ev C ≤ Ideal.span {x : C | x.val ∈ s} := by
  have ha : A ≤ C := fun x hx => hgen.symm ▸ Subring.subset_closure (Or.inl hx)
  let v := Subring.inclusion ha
  let t := {x : C | x.val ∈ s}
  have he : Subring.closure (Set.range v ∪ t) = ⊤ := by
    rw [eq_top_iff]
    let W := Subring.closure (Set.range v ∪ t)
    have h : C ≤ W.map C.subtype := by
      conv_lhs => rw [hgen]
      apply Subring.closure_le.mpr
      rintro x (hx|hx)
      · exact ⟨v ⟨x,hx⟩,Subring.subset_closure (Or.inl ⟨_,rfl⟩),rfl⟩
      · have hx' : x ∈ C := hgen.symm ▸ Subring.subset_closure (Or.inr hx)
        exact ⟨⟨x,hx'⟩,Subring.subset_closure (Or.inr hx),rfl⟩
    intro x _
    obtain ⟨y,hy,hy'⟩ := h x.2
    exact C.subtype_injective hy' ▸ hy
  have ht : Ideal.span t ≤ centre ev C := Ideal.span_le.mpr fun x hx => hz _ hx
  intro x hx
  obtain ⟨a,ha'⟩ := approx_closure v (Ideal.span t) he (fun _ h => Ideal.subset_span h) x
  have h1 := ht ha'
  have h2 : v a ∈ centre ev C := by
    rw [← sub_sub_cancel x (v a)]
    exact (centre ev C).sub_mem hx h1
  have h3 : a = 0 := hinj (by rw [map_zero]; exact h2)
  rwa [h3,map_zero,sub_zero] at ha'
end
end MO364658.Tube

namespace MO364658.Tube
open Filter
section
variable {B C : Type} [CommRing B] [CommRing C] [IsDomain B]

theorem extra_factor {L : Ideal C} {M : Ideal B} {f : C →+* B}
    {w : B} (hw : w ≠ 0) {m n : ℕ} (hn : n < m)
    (h : L.map f ≤ Ideal.span {w^m} * M) {x : B}
    {y : C} (hy : y ∈ L ^ 2) (he : f y = w^(n+m) * x) :
    x ∈ M ^ 2 ∧ x ∈ Ideal.span {w} := by
  have h1 := Ideal.mem_map_of_mem f hy
  rw [Ideal.map_pow,he] at h1
  have h2 := (pow_le_pow_left' h 2) h1
  rw [mul_pow,Ideal.span_singleton_pow,← pow_mul,Ideal.mem_span_singleton_mul] at h2
  obtain ⟨a,ha,ha'⟩ := h2
  have he' : x = w ^ (m-n) * a := by
    apply mul_left_cancel₀ (pow_ne_zero (n+m) hw)
    rw [← ha', ← mul_assoc,← pow_add,show n+m+(m-n)=m*2 by omega]
  rw [he']
  refine ⟨(M^2).mul_mem_left _ ha,Ideal.mem_span_singleton.mpr ?_⟩
  exact dvd_mul_of_dvd_left (dvd_pow_self w (by omega : m-n ≠ 0)) _

end
section
variable {S K : Type} [CommRing S] [IsDomain S] [Field K]
    (ev : S →+* K) (p : ℕ)

omit [IsDomain S] in
theorem shrink {A C B : Subring S} (s : Set S)
    (hgen : C = Subring.closure ((A : Set S) ∪ s))
    (hinj : Function.Injective (ev.comp A.subtype))
    (hz : ∀ x ∈ s, ev x = 0) {m : ℕ} (hm : (p : K) ≠ 0)
    (hs : ∀ x ∈ s, ∃ y ∈ B, (p : S)^m * y = x) (hcb : C ≤ B) :
    (centre ev C).map (Subring.inclusion hcb) ≤
      Ideal.span {(p : B)^m} * centre ev B := by
  rw [Ideal.map_le_iff_le_comap]
  refine (centre_generated ev A s hgen hinj hz).trans (Ideal.span_le.mpr ?_)
  intro x hx
  obtain ⟨y,hy,he⟩ := hs x.val hx
  have hv : ev y = 0 := by
    have h := congrArg ev he
    rw [map_mul,map_pow,map_natCast,hz _ hx] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hm)
  exact Ideal.mem_span_singleton_mul.mpr ⟨⟨y,hy⟩,hv,Subtype.ext (by
    change B.subtype ((p : B)^m * ⟨y,hy⟩) = x.val
    rw [map_mul,map_pow,map_natCast]
    exact he)⟩

theorem scaled_small {C : Subring S} (hc : DenseAt p C)
    (hp : (p : S) ≠ 0) (x : S) (hx : x ∈ RingHom.ker ev ^ 2) :
    ∀ᶠ m : ℕ in atTop, ∀ (B : Subring S) (hcb : C ≤ B),
      (centre ev C).map (Subring.inclusion hcb) ≤
        Ideal.span {(p : B)^m} * centre ev B →
        ∀ b : B, (p : S)^m * b.val = x → b ∈ centre ev B ^ 2 ∧ b ∈ Ideal.span {(p : B)} := by
  obtain ⟨n,y,hy,he⟩ := (dense_power ev p hc hx).exists
  filter_upwards [eventually_gt_atTop n] with m hm
  intro B hcb h b hb
  have hp' : (p : B) ≠ 0 := by
    intro hp0
    have h0 := congrArg B.subtype hp0
    rw [map_natCast,map_zero] at h0
    exact hp h0
  apply extra_factor hp' hm h hy
  apply B.subtype_injective
  rw [map_mul,map_pow,map_natCast,pow_add,mul_assoc]
  change y.val = (p : S)^n * ((p : S)^m * b.val)
  rw [hb,he]
end
end MO364658.Tube

namespace MO364658.Tube
open MvPolynomial
noncomputable section
section
variable {S O I J : Type} [CommRing S] [CommRing O]

def generated (a : O →+* S) (t : I → S) (z : J → S) :=
  Subring.closure ((a.range : Set S) ∪ (Set.range t ∪ Set.range z))

theorem mem_gen {a : O →+* S} {t : I → S} {z : J → S} :
    (∀ c, a c ∈ generated a t z) ∧ (∀ i, t i ∈ generated a t z) ∧ (∀ j, z j ∈ generated a t z) :=
  ⟨fun c => Subring.subset_closure (.inl ⟨c,rfl⟩),
    fun i => Subring.subset_closure (.inr (.inl ⟨i,rfl⟩)),
    fun j => Subring.subset_closure (.inr (.inr ⟨j,rfl⟩))⟩

def genMap (a : O →+* S) (t : I → S) (z : J → S) :
    MvPolynomial I O →+* generated a t z :=
  eval₂Hom (a.codRestrict _ mem_gen.1) (fun i => ⟨t i,mem_gen.2.1 i⟩)

theorem gen_comp (a : O →+* S) (t : I → S) (z : J → S) :
    (generated a t z).subtype.comp (genMap a t z) = eval₂Hom a t := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,genMap,eval₂Hom_C,eval₂Hom_C]; rfl
  · intro i
    rw [RingHom.comp_apply,genMap,eval₂Hom_X',eval₂Hom_X']; rfl

theorem gen_approx (a : O →+* S) (t : I → S) (z : J → S) (L : Ideal (generated a t z))
    (h : ∀ j, (⟨z j,mem_gen.2.2 j⟩ : generated a t z) ∈ L) :
    ∀ x, approx (genMap a t z) L x := by
  let B := generated a t z
  let s := fun j => (⟨z j,mem_gen.2.2 j⟩ : B)
  let W := Subring.closure (Set.range (genMap a t z) ∪ Set.range s)
  refine approx_closure _ _ (s := Set.range s) ?_ (by rintro _ ⟨j,rfl⟩; exact h j)
  have hW : B ≤ W.map B.subtype := by
    apply Subring.closure_le.mpr
    have hu : ∀ P, eval₂Hom a t P ∈ W.map B.subtype :=
      fun P => ⟨genMap a t z P,Subring.subset_closure (.inl ⟨_,rfl⟩),
        RingHom.congr_fun (gen_comp a t z) P⟩
    rintro _ (⟨c,rfl⟩|⟨i,rfl⟩|⟨j,rfl⟩)
    · change a c ∈ W.map B.subtype
      simpa only [eval₂Hom_C] using hu (C c)
    · change t i ∈ W.map B.subtype
      simpa only [eval₂Hom_X'] using hu (X i)
    · exact ⟨s j,Subring.subset_closure (.inr ⟨_,rfl⟩),rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y,hy,he⟩ := hW x.2
  exact B.subtype_injective he ▸ hy
end

section
variable {S K I : Type} [CommRing S] [Field K] [Algebra K S]

def Parameters (ev : S →+* K) (t : I → S) : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial I K), eval₂Hom (algebraMap K S) t P ∈ RingHom.ker ev ^ n →
    P ∈ idealOfVars I K ^ n

theorem Parameters.scale {ev : S →+* K} {t : I → S} (h : Parameters ev t)
    (a : I → K) (ha : ∀ i, a i ≠ 0) : Parameters ev (fun i => a i • t i) := by
  let v : MvPolynomial I K →+* MvPolynomial I K := eval₂Hom C (fun i => C (a i) * X i)
  let w : MvPolynomial I K →+* MvPolynomial I K := eval₂Hom C (fun i => C (a i)⁻¹ * X i)
  have he : (eval₂Hom (algebraMap K S) t).comp v =
      eval₂Hom (algebraMap K S) (fun i => a i • t i) := by
    ext <;> simp [v,Algebra.smul_def]
  have h1 : w.comp v = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [v,w]
    · intro i
      rw [RingHom.comp_apply, RingHom.id_apply]
      unfold w v
      rw [eval₂Hom_X',map_mul,eval₂Hom_C,eval₂Hom_X',← mul_assoc,
        ← map_mul,mul_inv_cancel₀ (ha i),map_one,one_mul]
  have h2 : (idealOfVars I K).map w ≤ idealOfVars I K := by
    rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change w (X i) ∈ idealOfVars I K
    rw [show w (X i) = _ from eval₂Hom_X' _ _ _]
    exact (idealOfVars I K).mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
  intro n P hP
  rw [← he] at hP
  have h3 := Ideal.mem_map_of_mem w (h n (v P) hP)
  rw [Ideal.map_pow, show w (v P) = P from RingHom.congr_fun h1 P] at h3
  exact pow_le_pow_left' h2 n h3

end
end
end MO364658.Tube

namespace MO364658.Tube
open Filter MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {S I J : Type} [CommRing S] [Algebra ℚ_[p] S]

def coeffs (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [Algebra ℚ_[p] S] :=
  (algebraMap ℚ_[p] S).comp (algebraMap ℤ_[p] ℚ_[p])

def divide (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [Algebra ℚ_[p] S]
    (n : ℕ) (x : S) := ((p : ℚ_[p]) ^ n)⁻¹ • x

theorem mul_divide (n : ℕ) (x : S) : (p : S)^n * divide p n x = x := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he := smul_inv_smul₀ (pow_ne_zero n hp) x
  rw [Algebra.smul_def,map_pow,map_natCast] at he
  exact he

theorem Parameters.scaled_jet {ev : S →+* ℚ_[p]} {t : I → S} (ht : Parameters ev t)
    (e : I → ℕ) (z : J → S) :
    JetCondition (genMap (coeffs p S) (fun i => divide p (e i) (t i)) z)
      (centre ev (generated (coeffs p S) (fun i => divide p (e i) (t i)) z)) := by
  let v := fun i => divide p (e i) (t i)
  let B := generated (coeffs p S) v z
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hv : Parameters ev v :=
    ht.scale (fun i => ((p : ℚ_[p])^(e i))⁻¹) (fun i => inv_ne_zero (pow_ne_zero _ hp))
  have hL : (centre ev B).map B.subtype ≤ RingHom.ker ev :=
    Ideal.map_le_iff_le_comap.mpr (fun _ h => h)
  have he : (eval₂Hom (algebraMap ℚ_[p] S) v).comp (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p])) =
      B.subtype.comp (genMap (coeffs p S) v z) := by
    rw [gen_comp]
    ext <;> simp [coeffs]
  intro n a ha
  have h := Ideal.mem_map_of_mem B.subtype ha
  rw [Ideal.map_pow] at h
  apply hv
  rw [← RingHom.comp_apply,he]
  exact pow_le_pow_left' hL n h

theorem Parameters.smooth {ev : S →+* ℚ_[p]} {t : I → S}
    {T : Type} [CommRing T] [Algebra (MvPolynomial I ℚ_[p]) T]
    [Algebra.FormallySmooth (MvPolynomial I ℚ_[p]) T]
    (f : T →ₐ[MvPolynomial I ℚ_[p]] MvPolynomial I ℚ_[p] ⧸ idealOfVars I ℚ_[p])
    (g : S →+* T) (hl : ∀ x ∈ RingHom.ker ev, f (g x) = 0)
    (hu : ∀ a, g (eval₂Hom (algebraMap ℚ_[p] S) t a) = algebraMap (MvPolynomial I ℚ_[p]) T a) :
    Parameters ev t := fun n a ha => smooth_contract _ f g (RingHom.ker ev) hl n ha _ (hu a)
end
end MO364658.Tube

namespace MO364658.Tube
open Filter MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {S I J : Type} [CommRing S] [Algebra ℚ_[p] S]

def raised (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [Algebra ℚ_[p] S]
    (t : I → S) (z : J → S) (m : ℕ) (e : I → ℕ) :=
  generated (coeffs p S) (fun i => divide p (e i) (t i)) (fun j => divide p m (z j))

def raisedMap (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [Algebra ℚ_[p] S]
    (t : I → S) (z : J → S) (m : ℕ) (e : I → ℕ) :
    MvPolynomial I ℤ_[p] →+* raised p t z m e :=
  genMap _ _ _

theorem divide_lt {m n : ℕ} (h : m ≤ n) (x : S) :
    (p : S)^(n-m) * divide p n x = divide p m x := by
  have hunit : IsUnit (p : S) := by
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simpa using (isUnit_iff_ne_zero.mpr hp).map (algebraMap ℚ_[p] S)
  apply (hunit.pow m).mul_left_cancel
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h,mul_divide,mul_divide]

theorem raised_le (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] S] (t : I → S) (z : J → S) {m n : ℕ} {e f : I → ℕ}
    (h : m ≤ n) (he : ∀ i, e i ≤ f i) :
    raised p t z m e ≤ raised p t z n f := by
  let B := raised p t z n f
  apply Subring.closure_le.mpr
  rintro _ (⟨a,rfl⟩|⟨i,rfl⟩|⟨j,rfl⟩)
  · exact mem_gen.1 a
  · change divide p (e i) (t i) ∈ B
    rw [← divide_lt (he i)]
    exact B.mul_mem (B.pow_mem (natCast_mem B _) _) (mem_gen.2.1 i)
  · change divide p m (z j) ∈ B
    rw [← divide_lt h]
    exact B.mul_mem (B.pow_mem (natCast_mem B _) _) (mem_gen.2.2 j)

theorem generated_le_raised (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] S] (t : I → S) (z : J → S)
    (m : ℕ) (e : I → ℕ) :
    generated (coeffs p S) t z ≤ raised p t z m e := by
  have h := raised_le p t z (Nat.zero_le m) (e := fun _ => 0) (f := e) (fun _ => Nat.zero_le _)
  unfold raised at *
  simpa only [divide,pow_zero,inv_one,one_smul] using h

theorem raised_shrink (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (t : I → S) (z : J → S)
    (ht : ∀ i, ev (t i) = 0) (hz : ∀ j, ev (z j) = 0)
    (m : ℕ) (e : I → ℕ) (he : ∀ i, m ≤ e i) :
    (centre ev.toRingHom (generated (coeffs p S) t z)).map
      (Subring.inclusion (generated_le_raised p t z m e)) ≤
    Ideal.span {(p : raised p t z m e)^m} * centre ev.toRingHom (raised p t z m e) := by
  apply shrink ev.toRingHom p (A := (coeffs p S).range) (Set.range t ∪ Set.range z) rfl
  · rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ h
    change ev (algebraMap ℚ_[p] S (algebraMap ℤ_[p] ℚ_[p] a)) =
      ev (algebraMap ℚ_[p] S (algebraMap ℤ_[p] ℚ_[p] b)) at h
    rw [AlgHom.commutes,AlgHom.commutes] at h
    exact Subtype.ext (congrArg (algebraMap ℚ_[p] S) h)
  · rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ht i
    · exact hz j
  · exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  · let B := raised p t z m e
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · refine ⟨divide p m (t i),?_,mul_divide _ _⟩
      rw [← divide_lt (he i)]
      exact B.mul_mem (B.pow_mem (natCast_mem B _) _) (mem_gen.2.1 i)
    · exact ⟨divide p m (z j),mem_gen.2.2 j,mul_divide _ _⟩
end
end MO364658.Tube

namespace MO364658.Tube
open Filter MvPolynomial
variable {p : ℕ} [Fact p.Prime] {S I J : Type} [CommRing S] [Algebra ℚ_[p] S] [IsDomain S]

theorem raised_poly [Finite J] (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (t : I → S) (z : J → S)
    (ht : ∀ i, ev (t i) = 0) (hz : ∀ j, z j ∈ RingHom.ker ev ^ 2)
    (hpar : Parameters ev.toRingHom t)
    (hden : DenseAt p (generated (coeffs p S) t z)) :
    ∀ᶠ m : ℕ in atTop, ∀ (e : I → ℕ), (∀ i, m ≤ e i) →
      ∃ φ : raised p t z m e →+* MvPolynomial I (ZMod p), Function.Surjective φ ∧
        RingHom.ker φ = Ideal.span {(p : raised p t z m e)} ∧
        φ.comp (raisedMap p t z m e) = MvPolynomial.map PadicInt.toZMod := by
  have hp : (p : S) ≠ 0 := by
    intro h
    have hh := congrArg ev h
    rw [map_natCast,map_zero] at hh
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hh
  have hz' : ∀ j, ev (z j) = 0 := fun j => Ideal.pow_le_self (by decide : 2 ≠ 0) (hz j)
  have hu := fun j => scaled_small ev.toRingHom p hden hp _ (hz j)
  have hu' := eventually_all.mpr hu
  filter_upwards [hu'] with m hm
  intro e he
  let B := raised p t z m e
  let v : J → B := fun j => ⟨divide p m (z j),mem_gen.2.2 j⟩
  have hs := raised_shrink ev t z ht hz' m e he
  have h : ∀ j, v j ∈ centre ev.toRingHom B ^ 2 ∧ v j ∈ Ideal.span {(p : B)} :=
    fun j => hm j B (generated_le_raised p t z m e) hs (v j) (mul_divide _ _)
  exact reduced_poly (raisedMap p t z m e) _ (hpar.scaled_jet e _) (gen_approx _ _ _ _ (fun j =>
    (h j).1)) (gen_approx _ _ _ _ (fun j => (h j).2))

end MO364658.Tube

namespace MO364658.Tube
open Filter MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {S I J : Type} [CommRing S] [Algebra ℚ_[p] S]

def widths (m n : ℕ) (i : Option I) := Option.elim i m (fun _ => n)

theorem transverse [Finite I] {t : Option I → S} {z : J → S}
    (hden : DenseAt p (generated (coeffs p S) t z)) (m : ℕ)
    {x : S} (hx : x ∈ Ideal.span (Set.range fun i => t (some i))) :
    ∀ᶠ n : ℕ in atTop, ∃ y ∈ raised p t z m (widths m (n+1)), (p : S) * y = x := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  have hs := eventually_all.mpr (fun i => hden.eventual (a i))
  filter_upwards [hs] with n hn
  let B := raised p t z m (widths m (n+1))
  refine ⟨∑ i, ((p : S)^n * a i) * divide p (n+1) (t (some i)),?_,?_⟩
  · apply B.sum_mem
    intro i _
    exact B.mul_mem (generated_le_raised _ _ _ _ _ (hn i)) (mem_gen.2.1 (some i))
  · rw [Finset.mul_sum,← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc (p : S) * (p^n * a i * divide p (n+1) (t (some i))) =
        a i * ((p : S)^(n+1) * divide p (n+1) (t (some i))) := by ring
      _ = _ := by rw [mul_divide]

theorem transfer [Finite I] {t : Option I → S} {z : J → S}
    (hden : DenseAt p (generated (coeffs p S) t z)) (m : ℕ)
    {x : S} (P : Polynomial ℤ_[p]) (b : raised p t z m (fun _ => m))
    (hx : x - Polynomial.eval₂ (coeffs p S) (divide p m (t none)) P - (p : S) * b.val ∈
      Ideal.span (Set.range fun i => t (some i))) :
    ∀ᶠ n : ℕ in atTop, ∀ φ : raised p t z m (widths m (n+1)) →+* MvPolynomial (Option I) (ZMod p),
      φ.comp (raisedMap p t z m (widths m (n+1))) = MvPolynomial.map PadicInt.toZMod →
      ∃ y : raised p t z m (widths m (n+1)), y.val = x ∧
        φ y = Polynomial.eval₂ (C.comp PadicInt.toZMod) (X none) P := by
  filter_upwards [transverse hden m hx,eventually_ge_atTop m] with n hn hmn
  intro φ hφ
  let e : Option I → ℕ := widths m (n+1)
  let B := raised p t z m e
  let u := raisedMap p t z m e
  let Q : MvPolynomial (Option I) ℤ_[p] := Polynomial.eval₂ C (X none) P
  have hu : B.subtype (u Q) = Polynomial.eval₂ (coeffs p S) (divide p m (t none)) P := by
    change (B.subtype.comp u) Q = _
    unfold B u raisedMap raised
    rw [gen_comp]
    unfold Q
    rw [Polynomial.hom_eval₂,eval₂Hom_X',eval₂Hom_comp_C]
    rfl
  have he : ∀ i : Option I, m ≤ e i := by
    rintro (_|i)
    · exact le_rfl
    · exact hmn.trans (Nat.le_succ _)
  obtain ⟨a,ha,ha'⟩ := hn
  let d : B := ⟨b.val,raised_le p t z (le_refl m) he b.2⟩
  let v : B := ⟨a,ha⟩
  refine ⟨u Q + p * (v + d),?_,?_⟩
  · change B.subtype (u Q + p * (v+d)) = x
    rw [map_add,map_mul,map_natCast,map_add,hu]
    change _ + (p : S)*(a+b.val) = x
    rw [mul_add,ha']
    ring
  · rw [map_add,map_mul,map_natCast,CharP.cast_eq_zero _ p,zero_mul,add_zero,
      show φ (u Q) = _ from RingHom.congr_fun hφ Q]
    unfold Q
    rw [Polynomial.hom_eval₂,map_X,map_comp_C]

end
end MO364658.Tube

namespace MO364658.Tube
open Polynomial
section
variable {R : Type} [CommRing R] [IsDomain R]

theorem polynomial_independence (P : R[X]) {d : ℕ} (hd : d ≤ P.natDegree)
    (q : Fin d → R[X]) (h : ∑ j, (q j).comp P * X ^ j.val = 0) :
    ∀ j, q j = 0 := by
  classical
  intro j
  by_contra hj
  let s := Finset.univ.filter (fun i => q i ≠ 0)
  let t := fun i => (q i).comp P * X ^ i.val
  have hne : ∀ i, q i ≠ 0 → (q i).comp P ≠ 0 := by
    intro i hi hz
    obtain ⟨_,he⟩ := (comp_eq_zero_iff.mp hz).resolve_left hi
    have h0 := congrArg natDegree he
    rw [natDegree_C] at h0
    exact (Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt (i.isLt.trans_le hd))) h0
  have hs : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s (fun i => (t i).natDegree) hs
  have hi' := (Finset.mem_filter.mp hi).2
  have hdeg : ∀ k, q k ≠ 0 → (t k).natDegree % P.natDegree = k.val := by
    intro k hk
    unfold t
    rw [natDegree_mul_X_pow _ (hne _ hk),natDegree_comp,add_comm,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (k.isLt.trans_le hd)]
  have ha := congrArg (fun f : R[X] => f.coeff (t i).natDegree) h
  change (∑ k, t k).coeff (t i).natDegree = (0 : R[X]).coeff _ at ha
  rw [finsetSum_coeff,Finset.sum_eq_single i,coeff_natDegree,coeff_zero] at ha
  · exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (hne i hi') (pow_ne_zero _ X_ne_zero))) ha
  · intro k _ hk
    by_cases hq : q k = 0
    · simp [t,hq]
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_ne (hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)) ?_
    intro hki
    apply hk
    apply Fin.ext
    rw [← hdeg k hq,← hdeg i hi',hki]
  · simp
end
end MO364658.Tube

namespace MO364658.Tube
section
open MvPolynomial
variable {I O k : Type} [CommRing O] [Field k]

theorem transverse_independent (v : O →+* k) (P : Polynomial k) {d : ℕ}
    (hd : d ≤ P.natDegree)
    (θ : MvPolynomial (Option I) O →+* MvPolynomial (Option I) k)
    (hc : ∀ c, θ (C c) = C (v c)) (ht : ∀ i, θ (X (some i)) = X (some i))
    (hp : θ (X none) = Polynomial.eval₂ C (X none) P)
    (a : Fin d → MvPolynomial (Option I) O)
    (h : ∑ j, θ (a j) * X none ^ j.val = 0) :
    ∀ j, MvPolynomial.map v (a j) = 0 := by
  let E := optionEquivLeft k I
  let G := Polynomial.compRingHom (P.map (C : k →+* MvPolynomial I k))
  have he : E.toRingHom.comp θ = G.comp (E.toRingHom.comp (MvPolynomial.map v)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [E,G,hc,optionEquivLeft_C]
    · rintro (_|i)
      · rw [RingHom.comp_apply,hp,RingHom.comp_apply,RingHom.comp_apply,map_X]
        have h1 : E.toRingHom.comp C = Polynomial.C.comp C := RingHom.ext (fun r => optionEquivLeft_C k I r)
        rw [Polynomial.hom_eval₂,h1,show E.toRingHom (X none) = Polynomial.X from optionEquivLeft_X_none ..]
        unfold G
        rw [Polynomial.coe_compRingHom_apply,Polynomial.X_comp,← Polynomial.eval₂_map]
        simp
      · simp [E,G,ht]
  have he' : ∀ q, E (θ q) = (E (MvPolynomial.map v q)).comp (P.map C) :=
    fun q => RingHom.congr_fun he q
  have hd' : d ≤ (P.map (C : k →+* MvPolynomial I k)).natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective (C_injective _ _)]
  have h0 := congrArg E h
  rw [map_sum,map_zero] at h0
  simp only [map_mul,map_pow,he',show E (X none) = Polynomial.X from optionEquivLeft_X_none ..] at h0
  intro j
  exact E.injective ((polynomial_independence _ hd' (fun i => E (MvPolynomial.map v (a i))) h0 j).trans
    (map_zero E).symm)
end
end MO364658.Tube

namespace MO364658.Tube
open MvPolynomial
section
variable {P S : Type} [CommRing P] [CommRing S]

def DegreeBound (τ : P →+* S) (d : ℕ) : Prop :=
  letI := τ.toAlgebra
  ∀ v : Option (Fin d) → S, ¬ LinearIndependent P v

theorem DegreeBound.restrict {τ : P →+* S} {d : ℕ} (h : DegreeBound τ d)
    {B : Subring S} (hb : ∀ x, τ x ∈ B) : DegreeBound (τ.codRestrict B hb) d := by
  let := τ.toAlgebra
  let := (τ.codRestrict B hb).toAlgebra
  intro v
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp (h (B.subtype ∘ v))
  refine Fintype.not_linearIndependent_iff.mpr ⟨a,B.subtype_injective ?_,i,hi⟩
  simp only [Algebra.smul_def,map_sum,map_mul,map_zero]
  simp only [Algebra.smul_def] at ha
  exact ha
end

section
variable {S I : Type} [CommRing S] [IsDomain S] [Finite I] {p : ℕ} [Fact p.Prime]

theorem disc_from_residue
    (τ : MvPolynomial (Option I) ℤ_[p] →+* S)
    (hp : IsUnit (p : S)) {d : ℕ} (hd : 0 < d) (hbd : DegreeBound τ d)
    (hcl : ClearIntegral p τ) (B : Subring S) (hb : ∀ a, τ a ∈ B)
    (hden : DenseAt p B)
    (φ : B →+* MvPolynomial (Option I) (ZMod p))
    (hs : Function.Surjective φ) (hk : RingHom.ker φ = Ideal.span {(p : B)})
    (P : Polynomial (ZMod p)) (hP : d ≤ P.natDegree)
    (hc : ∀ c, φ (τ.codRestrict B hb (C c)) = C (PadicInt.toZMod c))
    (ht : ∀ i, φ (τ.codRestrict B hb (X (some i))) = X (some i))
    (hf : φ (τ.codRestrict B hb (X none)) = Polynomial.eval₂ C (X none) P) :
    Function.Injective τ ∧ DiscOrder p τ := by
  classical
  let u := τ.codRestrict B hb
  obtain ⟨y,hy⟩ := hs (X none)
  let b := fun j : Fin d => y ^ j.val
  have hind : ∀ a : Fin d → MvPolynomial (Option I) ℤ_[p],
      (∑ j, φ (u (a j)) * φ (b j)) = 0 → ∀ j, (p : MvPolynomial (Option I) ℤ_[p]) ∣ a j := by
    intro a ha j
    rw [Projective.poly_dvd_iff]
    refine transverse_independent PadicInt.toZMod P hP (φ.comp u) hc ht hf a ?_ j
    simpa only [RingHom.comp_apply,b,map_pow,hy] using ha
  have hn : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hu : u p ≠ 0 := by
    intro h
    have h0 : τ p = 0 := congrArg B.subtype h
    rw [map_natCast] at h0
    exact hp.ne_zero h0
  have hin := inj_of_indep (Projective.poly_prime p _) u hu φ b hind
  have hi : Function.Injective τ := fun _ _ h => hin (B.subtype_injective h)
  let := Fintype.ofFinite (Option I)
  let e := (renameEquiv (ZMod p) (Fintype.equivFin (Option I))).toRingEquiv
  have he : RingHom.ker (e.toRingHom.comp φ) = RingHom.ker φ := by
    ext a
    change e (φ a) = 0 ↔ φ a = 0
    exact map_eq_zero_iff e e.injective
  refine ⟨hi,disc_of_rank (Projective.poly_prime p _) τ hi hcl hp B hb hden
    (e.toRingHom.comp φ) (e.surjective.comp hs) (he.trans hk) b ?_ (hbd.restrict hb)⟩
  intro a ha
  apply hind
  apply e.injective
  rw [map_zero,map_sum]
  simp only [map_mul]
  exact ha
end

end MO364658.Tube

namespace MO364658
section
variable {P Q S : Type} [CommRing P] [CommRing Q] [CommRing S]

theorem integral_comp_elem {u : P →+* Q} (hu : u.IsIntegral) (τ : Q →+* S) {x : S}
    (hx : τ.IsIntegralElem x) : (τ.comp u).IsIntegralElem x := by
  let := u.toAlgebra
  let := τ.toAlgebra
  let := (τ.comp u).toAlgebra
  have : IsScalarTower P Q S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral P Q := ⟨hu⟩
  exact isIntegral_trans (R := P) (A := Q) x hx

theorem DiscOrder.integral_precomp {u : P →+* Q} (hu : u.IsIntegral) {τ : Q →+* S} {p : ℕ}
    (h : DiscOrder p τ) : DiscOrder p (τ.comp u) := by
  obtain ⟨d,B,φ,hs,hk,he⟩ := h
  exact ⟨d,B,φ,hs,hk,fun x => (he x).trans ⟨integral_comp_elem hu τ,
    RingHom.IsIntegralElem.of_comp⟩⟩

end

namespace Tube
open MvPolynomial
noncomputable section
variable {I O : Type} [CommRing O]

def weights (O I : Type) [CommRing O] (n : ℕ) :
    MvPolynomial (Option I) O →+* MvPolynomial (Option I) O :=
  eval₂Hom C (fun j => Option.elim j (X none) (fun i => X (some i) ^ n))

theorem weights_injective {n : ℕ} (hn : 0 < n) : Function.Injective (weights O I n) := by
  let e := (optionEquivLeft O I).toRingHom
  let f := Polynomial.mapRingHom (expand (σ := I) (R := O) n).toRingHom
  have he : e.comp (weights O I n) = f.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [e,f,weights,optionEquivLeft_C]
    · rintro (_|i) <;> simp [e,f,weights]
  have hf : Function.Injective f := Polynomial.map_injective _ (expand_injective hn)
  have he' : Function.Injective e := (optionEquivLeft O I).injective
  have h : Function.Injective (e.comp (weights O I n)) := by rw [he]; exact hf.comp he'
  exact fun _ _ hxy => h (congrArg e hxy)

theorem weights_integral {n : ℕ} (hn : 0 < n) : (weights O I n).IsIntegral := by
  let u := weights O I n
  intro x
  change u.IsIntegralElem x
  induction x using MvPolynomial.induction_on with
  | C c => simpa only [u,weights,eval₂Hom_C] using u.isIntegralElem_map (x := C c)
  | add x y hx hy => exact RingHom.IsIntegralElem.add u hx hy
  | mul_X x i hx =>
    refine RingHom.IsIntegralElem.mul u hx ?_
    cases i with
    | none => simpa [u,weights] using u.isIntegralElem_map (x := X none)
    | some i =>
      have hu : u.IsIntegralElem (X (some i) ^ n) := by
        simpa [u,weights] using u.isIntegralElem_map (x := X (some i))
      let := u.toAlgebra
      exact _root_.IsIntegral.of_pow (R := MvPolynomial (Option I) O) hn hu
end
end Tube
end MO364658

namespace MO364658.Tube
open Filter MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {S I J : Type} [CommRing S] [Algebra ℚ_[p] S]

def unweighted (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [Algebra ℚ_[p] S]
    (t : Option I → S) (x : S) (n : ℕ) : MvPolynomial (Option I) ℤ_[p] →+* S :=
  eval₂Hom (coeffs p S) (fun j => Option.elim j x (fun i => divide p n (t (some i))))

variable [IsDomain S] [Finite I] [Finite J]

omit [IsDomain S] [Finite I] [Finite J] in
theorem lifted_map (t : Option I → S) (z : J → S) (x : S) (m n : ℕ)
    (φ : raised p t z m (widths m n) →+* MvPolynomial (Option I) (ZMod p))
    (hφ : φ.comp (raisedMap p t z m (widths m n)) = MvPolynomial.map PadicInt.toZMod)
    (P : Polynomial ℤ_[p]) (y : raised p t z m (widths m n)) (hy : y.val = x)
    (hf : φ y = Polynomial.eval₂ (C.comp PadicInt.toZMod) (X none) P) :
    ∃ u : MvPolynomial (Option I) ℤ_[p] →+* raised p t z m (widths m n),
      (raised p t z m (widths m n)).subtype.comp u = unweighted p t x n ∧
      (∀ c, φ (u (C c)) = C (PadicInt.toZMod c)) ∧
      (∀ i, φ (u (X (some i))) = X (some i)) ∧
      φ (u (X none)) = Polynomial.eval₂ C (X none) (P.map PadicInt.toZMod) := by
  let v := raisedMap p t z m (widths m n)
  let u := eval₂Hom (v.comp C) (fun j => Option.elim j y (fun i => v (X (some i))))
  have h0 : ∀ q, φ (v q) = MvPolynomial.map PadicInt.toZMod q := RingHom.congr_fun hφ
  refine ⟨u,?_,?_,?_,?_⟩
  · have hv : (raised p t z m (widths m n)).subtype.comp v =
        eval₂Hom (coeffs p S) (fun i => divide p (widths m n i) (t i)) := gen_comp _ _ _
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,unweighted,eval₂Hom_C]
      rw [eval₂Hom_C,RingHom.comp_apply,← RingHom.comp_apply,hv,eval₂Hom_C]
    · rintro (_|i)
      · simp only [u,unweighted,RingHom.comp_apply,eval₂Hom_X',Option.elim_none]
        exact hy
      · simp only [u,unweighted,RingHom.comp_apply,eval₂Hom_X',Option.elim_some]
        rw [← RingHom.comp_apply,hv,eval₂Hom_X']
        rfl
  · intro c
    rw [show u (C c) = v (C c) from eval₂Hom_C _ _ _,h0,map_C]
  · intro i
    rw [show u (X (some i)) = v (X (some i)) from eval₂Hom_X' _ _ _,h0,map_X]
  · rw [show u (X none) = y from eval₂Hom_X' _ _ _,hf,Polynomial.eval₂_map]

omit [Finite J] in
theorem disc_unweighted (t : Option I → S) (z : J → S) (x : S) (m n : ℕ)
    (hden : DenseAt p (generated (coeffs p S) t z))
    (φ : raised p t z m (widths m n) →+* MvPolynomial (Option I) (ZMod p))
    (hs : Function.Surjective φ)
    (hk : RingHom.ker φ = Ideal.span {(p : raised p t z m (widths m n))})
    (hφ : φ.comp (raisedMap p t z m (widths m n)) = MvPolynomial.map PadicInt.toZMod)
    (P : Polynomial ℤ_[p]) (y : raised p t z m (widths m n)) (hy : y.val = x)
    (hf : φ y = Polynomial.eval₂ (C.comp PadicInt.toZMod) (X none) P)
    {d : ℕ} (hd : 0 < d) (hP : d ≤ (P.map PadicInt.toZMod).natDegree)
    (hbd : DegreeBound (unweighted p t x n) d) (hcl : ClearIntegral p (unweighted p t x n)) :
    Function.Injective (unweighted p t x n) ∧ DiscOrder p (unweighted p t x n) := by
  obtain ⟨u,hu,hc,ht,he⟩ := lifted_map t z x m n φ hφ P y hy hf
  have hp : IsUnit (p : S) := by
    have hp' : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simpa using (isUnit_iff_ne_zero.mpr hp').map (algebraMap ℚ_[p] S)
  let B := raised p t z m (widths m n)
  have hb : ∀ a, unweighted p t x n a ∈ B := fun a =>
    RingHom.congr_fun hu a ▸ (u a).2
  have hdens : DenseAt p B := by
    intro r
    obtain ⟨k,hk'⟩ := hden r
    exact ⟨k,generated_le_raised p t z m (widths m n) hk'⟩
  have hres : (unweighted p t x n).codRestrict B hb = u :=
    RingHom.ext fun a => Subtype.ext (RingHom.congr_fun hu a).symm
  exact disc_from_residue _ hp hd hbd hcl B hb hdens φ hs hk _ hP (by rw [hres]; exact hc)
    (by rw [hres]; exact ht) (by rw [hres]; exact he)
end
end MO364658.Tube

namespace MO364658.Tube
open Filter MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {S I J : Type} [CommRing S] [Algebra ℚ_[p] S]

def weighted (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [Algebra ℚ_[p] S]
    (t : Option I → S) (x : S) (h n : ℕ) :=
  (unweighted p t x n).comp (weights ℤ_[p] I h)

def Certified (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [Algebra ℚ_[p] S]
    (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (u : MvPolynomial I ℤ_[p] →+* S) : Prop :=
  Function.Injective u ∧ DiscOrder p u ∧
  ∃ a : I → ℤ_[p], ∀ j, ev (u (X j)) = algebraMap ℤ_[p] ℚ_[p] (a j)

theorem ev_mem (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (t : I → S) (z : J → S)
    (ht : ∀ i, ev (t i) = 0) (hz : ∀ j, ev (z j) = 0) (m : ℕ) (e : I → ℕ) :
    raised p t z m e ≤ (algebraMap ℤ_[p] ℚ_[p]).range.comap ev.toRingHom := by
  apply Subring.closure_le.mpr
  rintro _ (⟨a,rfl⟩|⟨i,rfl⟩|⟨j,rfl⟩)
  · exact ⟨a, (ev.commutes (algebraMap ℤ_[p] ℚ_[p] a)).symm⟩
  · change ev (divide p (e i) (t i)) ∈ (algebraMap ℤ_[p] ℚ_[p]).range
    simp [divide,ht]
  · change ev (divide p m (z j)) ∈ (algebraMap ℤ_[p] ℚ_[p]).range
    simp [divide,hz]

def Liftable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [Algebra ℚ_[p] S]
    (t : Option I → S) (z : J → S) (m : ℕ) (x : S) (d : ℕ) : Prop :=
  ∃ (P : Polynomial ℤ_[p]) (b : raised p t z m (fun _ => m)),
    d ≤ (P.map PadicInt.toZMod).natDegree ∧
    x - Polynomial.eval₂ (coeffs p S) (divide p m (t none)) P - (p : S) * b.val ∈
      Ideal.span (Set.range fun i => t (some i))

def Ready {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra ℚ_[p] S]
    (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (t : Option I → S) (z : J → S) (m : ℕ) : Prop :=
  ∀ (x : S) (d : ℕ), 0 < d → Liftable p t z m x d →
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 0 < h →
      DegreeBound (unweighted p t x (n+1)) d →
      ClearIntegral p (weighted p t x h (n+1)) → Certified p ev (weighted p t x h (n+1))

variable [IsDomain S] [Finite I] [Finite J]

set_option maxHeartbeats 800000 in
theorem certify (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (t : Option I → S) (z : J → S)
    (ht : ∀ i, ev (t i) = 0) (hz : ∀ j, z j ∈ RingHom.ker ev ^ 2)
    (hpar : Parameters ev.toRingHom t)
    (hden : DenseAt p (generated (coeffs p S) t z)) :
    ∀ᶠ m : ℕ in atTop, Ready ev t z m := by
  filter_upwards [raised_poly ev t z ht hz hpar hden] with m hm
  rintro x d hd ⟨P,b,hP,hb⟩
  filter_upwards [transfer hden m P b hb,eventually_ge_atTop m] with n hn hmn
  intro h hh hbd hcl
  have he : ∀ i : Option I, m ≤ widths m (n+1) i := by
    rintro (_|i)
    · exact le_rfl
    · exact hmn.trans (Nat.le_succ _)
  obtain ⟨φ,hs,hk,hφ⟩ := hm (widths m (n+1)) he
  obtain ⟨y,hy,hy'⟩ := hn φ hφ
  have hc : ClearIntegral p (unweighted p t x (n+1)) := by
    intro r
    obtain ⟨l,hl⟩ := hcl r
    exact ⟨l,RingHom.IsIntegralElem.of_comp hl⟩
  obtain ⟨hi,hdisc⟩ := disc_unweighted t z x m _ hden φ hs hk hφ P y hy hy' hd hP hbd hc
  have hz' : ∀ j, ev (z j) = 0 := fun j => Ideal.pow_le_self (by decide : 2 ≠ 0) (hz j)
  obtain ⟨a,ha⟩ := ev_mem ev t z ht hz' m (widths m (n+1)) y.2
  change algebraMap ℤ_[p] ℚ_[p] a = ev y.val at ha
  rw [hy] at ha
  refine ⟨hi.comp (weights_injective hh),hdisc.integral_precomp (weights_integral hh),
    fun j => Option.elim j a (fun _ => 0),?_⟩
  rintro (_|i)
  · simpa [weighted,weights,unweighted] using ha.symm
  · simp [weighted,weights,unweighted,divide,ht,zero_pow hh.ne']

end
end MO364658.Tube

namespace MO364658.Tube
open Module
section
variable {Q S : Type} [CommRing Q] [IsDomain Q] [CommRing S] [Algebra Q S]
open scoped Pointwise in
theorem dimension_nakayama [Module.Finite Q S] {d : ℕ} (b : Fin d → S)
    (I : Ideal Q) (hi : I ≠ ⊤)
    (hb : ⊤ ≤ Submodule.span Q (Set.range b) ⊔ I • (⊤ : Submodule Q S))
    (v : Option (Fin d) → S) : ¬ LinearIndependent Q v := by
  intro hv
  obtain ⟨r,hr,he⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := Q) (M := S)) le_rfl hb
  have hr' : r ≠ 0 := by
    rintro rfl
    rw [zero_sub] at hr
    exact hi (I.eq_top_iff_one.mpr (neg_mem_iff.mp hr))
  let w := fun i => r • v i
  have hw : LinearIndependent Q w := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    have h : ∑ j, (a j * r) • v j = 0 := by simpa only [mul_smul] using ha
    exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hv) _ h i)).resolve_right hr'
  have hle : Submodule.span Q (Set.range w) ≤ Submodule.span Q (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact he (Submodule.smul_mem_pointwise_smul (v i) r ⊤ (Submodule.mem_top))
  have : Module.Finite Q (Submodule.span Q (Set.range b)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range b))
  have h := (Submodule.finrank_mono hle).trans (finrank_range_le_card b)
  rw [finrank_span_eq_card hw,Fintype.card_option] at h
  omega
end

section
variable {Q S T : Type} [CommRing Q] [IsDomain Q] [CommRing S] [CommRing T]

theorem dimension_of_quotient (u : Q →+* S) (hu : u.Finite) {d : ℕ} (b : Fin d → S)
    (π : S →+* T) (I : Ideal Q) (hi : I ≠ ⊤)
    (hk : RingHom.ker π ≤ I.map u)
    (hb : ∀ x : S, ∃ a : Fin d → Q, ∑ j, π (u (a j)) * π (b j) = π x) :
    letI := u.toAlgebra
    ∀ v : Option (Fin d) → S, ¬ LinearIndependent Q v := by
  let := u.toAlgebra
  have : Module.Finite Q S := hu
  apply dimension_nakayama b I hi
  intro x _
  obtain ⟨a,ha⟩ := hb x
  let y := ∑ j, u (a j) * b j
  have hy : y ∈ Submodule.span Q (Set.range b) := by
    refine (Submodule.mem_span_range_iff_exists_fun Q).mpr ⟨a,?_⟩
    simp only [Algebra.smul_def]
    rfl
  have hxy : x-y ∈ RingHom.ker π := by
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    simp only [y,map_sum,map_mul,ha]
  have hle : x-y ∈ I • (⊤ : Submodule Q S) := by
    rw [Ideal.smul_top_eq_map]
    exact hk hxy
  exact Submodule.mem_sup.mpr ⟨y,hy,x-y,hle,by abel⟩
end
end MO364658.Tube

namespace MO364658.Tube
open MvPolynomial
section
variable {p : ℕ} [Fact p.Prime] {S I : Type} [CommRing S] [Algebra ℚ_[p] S]

omit [Algebra ℚ_[p] S] in
theorem degree_over_base
    {τ : MvPolynomial I ℤ_[p] →+* S} {v : MvPolynomial I ℚ_[p] →+* S}
    (h : v.comp (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p])) = τ)
    {d : ℕ} (hd : DegreeBound v d) : DegreeBound τ d := by
  let := τ.toAlgebra
  let := v.toAlgebra
  let : Algebra (MvPolynomial I ℤ_[p]) (MvPolynomial I ℚ_[p]) :=
    MvPolynomial.algebraMvPolynomial
  have : IsScalarTower (MvPolynomial I ℤ_[p]) (MvPolynomial I ℚ_[p]) S :=
    IsScalarTower.of_algebraMap_eq fun a => RingHom.congr_fun h.symm a
  intro b hb
  have := padic_isLocalizationAway p
  exact hd b (hb.localization (MvPolynomial I ℚ_[p])
    ((Submonoid.powers (p : ℤ_[p])).map (C (σ := I))))

theorem finite_over_parameters [Algebra.FiniteType ℚ_[p] S]
    {v : MvPolynomial I ℚ_[p] →+* S} (h : ∀ c, v (C c) = algebraMap ℚ_[p] S c)
    {P : Type} [CommRing P] {τ : P →+* S} (u : P →+* MvPolynomial I ℚ_[p])
    (he : v.comp u = τ) (hcl : ClearIntegral p τ) : v.Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨?_,?_⟩
  · intro x
    obtain ⟨n,hn⟩ := hcl x
    rw [← he,mul_comm] at hn
    have hx := RingHom.IsIntegralElem.of_comp hn
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    apply RingHom.IsIntegralElem.of_mul_unit v x ((p : S)^n) (C ((p : ℚ_[p])^n)⁻¹) _ hx
    rw [h]
    have h0 := congrArg (algebraMap ℚ_[p] S) (inv_mul_cancel₀ (pow_ne_zero n hp))
    rw [map_mul,map_one,map_pow,map_natCast] at h0
    exact h0
  · have h' : v.comp C = algebraMap ℚ_[p] S := RingHom.ext h
    apply RingHom.FiniteType.of_comp_finiteType (f := C)
    rw [h']
    exact RingHom.finiteType_algebraMap.mpr inferInstance

def SpansOver {K T : Type} [Field K] [CommRing T] [Algebra K T] (k : K →+* T) (x : T)
    (d : ℕ) : Prop :=
  ∃ b : Fin d → T, ∀ y : T, ∃ q : Fin d → Polynomial K,
    ∑ i, Polynomial.eval₂ k x (q i) * b i = y

theorem degree_curve [Algebra.FiniteType ℚ_[p] S]
    {T : Type} [CommRing T] [Algebra ℚ_[p] T] (π : S →ₐ[ℚ_[p]] T) (hs : Function.Surjective π)
    (t : Option I → S) (x : S)
    (hk : RingHom.ker π ≤ Ideal.span {x} ⊔ Ideal.span (Set.range fun i => t (some i))) (n : ℕ) {d : ℕ}
    (hd : SpansOver (algebraMap ℚ_[p] T) (π x) d)
    (hcl : ClearIntegral p (unweighted p t x n)) :
    DegreeBound (unweighted p t x n) d := by
  let v := eval₂Hom (algebraMap ℚ_[p] S)
    (fun j => Option.elim j x (fun i => divide p n (t (some i))))
  let u := MvPolynomial.map (σ := Option I) (algebraMap ℤ_[p] ℚ_[p])
  have he : v.comp u = unweighted p t x n := by
    ext <;> simp [v,u,unweighted,coeffs]
  have hf := finite_over_parameters (v := v) (fun c => eval₂Hom_C _ _ c) u he hcl
  let L := idealOfVars (Option I) ℚ_[p]
  have hl : L ≠ ⊤ := by
    have hle : L ≤ RingHom.ker (eval (fun _ => 0)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (eval (fun _ : Option I => (0 : ℚ_[p]))) (X i) = 0
      rw [eval_X]
    intro h
    have h0 := hle (show (1 : MvPolynomial (Option I) ℚ_[p]) ∈ L by rw [h]; trivial)
    simp at h0
  have hker : RingHom.ker π.toRingHom ≤ L.map v := by
    refine hk.trans (sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) (Ideal.span_le.mpr ?_))
    · have hX := Ideal.mem_map_of_mem v
        (show X none ∈ L from Ideal.subset_span ⟨none,rfl⟩)
      simpa [v] using hX
    rintro _ ⟨i,rfl⟩
    have hX := Ideal.mem_map_of_mem v
      (show X (some i) ∈ L from Ideal.subset_span ⟨some i,rfl⟩)
    change t (some i) ∈ L.map v
    rw [← mul_divide (p := p) n (t (some i))]
    apply (L.map v).mul_mem_left
    simpa [v] using hX
  obtain ⟨b,hb⟩ := hd
  choose a ha using fun i => hs (b i)
  refine degree_over_base he (dimension_of_quotient v hf a π.toRingHom L hl hker ?_)
  intro y
  obtain ⟨q,hq⟩ := hb (π y)
  refine ⟨fun i => Polynomial.eval₂ C (X none) (q i),?_⟩
  have hc : v.comp C = algebraMap ℚ_[p] S := eval₂Hom_comp_C _ _
  have hπ : π.toRingHom.comp (algebraMap ℚ_[p] S) = algebraMap ℚ_[p] T :=
    RingHom.ext fun c => π.commutes c
  refine Eq.trans ?_ hq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.hom_eval₂,hc,Polynomial.hom_eval₂,hπ,show v (X none) = x from eval₂Hom_X' _ _ _,
    show π.toRingHom (a i) = b i from ha i]
  rfl
end
end MO364658.Tube

namespace MO364658.Curve.Poles
open Module
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {R : Subalgebra K F} [IsDedekindDomain R] (D : Poles K R)

theorem power_quotient {I : Ideal R} (hi : I ≠ 0) {a : ℕ}
    (ha : 2 * D.N + D.g + finrank K (R ⧸ I) ≤ a) :
    finrank K (D.L a ⊓ I.restrictScalars K : Submodule K R) +
      finrank K (R ⧸ I) + D.g = a + 1 := by
  let b := finrank K (R ⧸ I) + (D.N + D.g)
  have := D.fin a
  have := D.fin b
  have hh := D.many hi (c := D.N+D.g) (by omega) 1
  rw [one_mul,pow_one] at hh
  have hn : D.L b ⊓ I.restrictScalars K ≠ ⊥ := by
    intro hn
    unfold b at hn
    rw [hn,finrank_bot] at hh
    omega
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hax := (D.mem hx' b).mp hx.1
  have hxi : Ideal.span {x} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx.2)
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (D.L a)
  have hf : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y,hy,hz⟩ := D.residues hx' (a := a) (by unfold b at hax; omega) z
    exact ⟨⟨y,hy⟩,(Ideal.Quotient.eq.mpr (hxi hz)).symm⟩
  have he : finrank K (LinearMap.range f) + finrank K (D.L a ⊓ I.restrictScalars K :
      Submodule K R) = finrank K (D.L a) := quotient_rank (D.L a) I
  rw [hf,finrank_top] at he
  rw [add_comm (finrank K (D.L a ⊓ I.restrictScalars K : Submodule K R)),he]
  exact D.stable a (by omega)

omit [IsDedekindDomain R] in
theorem sections_finite (J : Ideal R) (z : R) (n : ℕ) : FiniteDimensional K (D.sections J z n) := by
  have := D.fin (n * pole K z)
  have h : FiniteDimensional K (D.L (n * pole K z) ⊓ (J ^ n).restrictScalars K : Submodule K R) :=
    Submodule.finiteDimensional_of_le inf_le_left
  exact Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp h).map _)

theorem sections_formula {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0)
    {z : R} (hz : z ≠ 0) (hij : I * J = Ideal.span {z}) {n : ℕ}
    (hn : 2*D.N+D.g ≤ n * finrank K (R ⧸ I)) :
    finrank K (D.sections J z n) + D.g = n * finrank K (R ⧸ I) + 1 := by
  have he : pole K z = finrank K (R ⧸ I) + finrank K (R ⧸ J) := by
    unfold pole
    rw [← hij,quotient_mul K D.finiteQuot hi hj]
  have hn' : 2*D.N+D.g+finrank K (R ⧸ J^n) ≤ n * pole K z := by
    rw [he,D.length_pow hj,mul_add]
    omega
  have h := D.power_quotient (pow_ne_zero n hj) hn'
  rw [D.length_pow hj] at h
  have h0 : (z : F) ≠ 0 := fun he => hz (Subtype.ext he)
  have hin : Function.Injective (((z : F)^n)⁻¹ • R.val.toLinearMap) := by
    intro x y hxy
    exact Subtype.ext (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ h0)) hxy)
  unfold sections space
  rw [← (Submodule.equivMapOfInjective _ hin _).finrank_eq]
  rw [he,mul_add] at h ⊢
  omega

theorem sections_product {J : Ideal R} {z : R} {n m : ℕ} {x y : F}
    (hx : x ∈ D.sections J z n) (hy : y ∈ D.sections J z m) :
    x*y ∈ D.sections J z (n+m) := by
  obtain ⟨a,ha,ha',rfl⟩ := D.mem_space.mp hx
  obtain ⟨b,hb,hb',rfl⟩ := D.mem_space.mp hy
  apply D.mem_space.mpr
  refine ⟨a*b,?_,?_,?_⟩
  · rw [add_mul]; exact D.mul_mem ha hb
  · rw [pow_add]; exact Ideal.mul_mem_mul ha' hb'
  · rw [pow_add,mul_inv_rev,Subalgebra.coe_mul]
    ring

theorem sections_one {J : Ideal R} {z : R} (hz : z ≠ 0) (hm : z ∈ J) (n : ℕ) :
    (1 : F) ∈ D.sections J z n := by
  have hz' : (z : F) ≠ 0 := fun e => hz (Subtype.ext e)
  refine D.mem_space.mpr ⟨z^n,?_,Ideal.pow_mem_pow hm _,?_⟩
  · rw [D.mem (pow_ne_zero _ hz),D.pole_pow hz]
  · rw [Subalgebra.coe_pow,inv_mul_cancel₀ (pow_ne_zero _ hz')]

theorem sections_mono {J : Ideal R} {z : R} (hz : z ≠ 0) (hm : z ∈ J) :
    Monotone (D.sections J z) := by
  intro a b hab x hx
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hab
  simpa only [mul_one] using D.sections_product hx (D.sections_one hz hm n)
end MO364658.Curve.Poles

namespace MO364658.Curve.Poles
open Module
section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem bounded_union (W : ℕ → Submodule K V) (hw : Monotone W)
    (hfin : ∀ n, FiniteDimensional K (W n)) (h : ∀ x, ∃ n, x ∈ W n)
    {d k : ℕ} (hbound : ∀ n, k ≤ n → finrank K (W n) ≤ d) :
    FiniteDimensional K V ∧ finrank K V ≤ d := by
  classical
  let P := fun r => ∃ n, k ≤ n ∧ finrank K (W n) = r
  obtain ⟨m,hm,hfm⟩ := Nat.findGreatest_spec (P := P) (hbound k le_rfl) ⟨k,le_rfl,rfl⟩
  have htop : W m = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨n,hx⟩ := h x
    have he : W m = W (m+n) := by
      have := hfin (m+n)
      apply Submodule.eq_of_le_of_finrank_le (hw (Nat.le_add_right _ _))
      rw [hfm]
      exact Nat.le_findGreatest (hbound _ (hm.trans (Nat.le_add_right _ _)))
        ⟨_,hm.trans (Nat.le_add_right _ _),rfl⟩
    rw [he]
    exact hw (Nat.le_add_left n m) hx
  have hdim := hbound m hm
  have hf := hfin m
  rw [htop] at hdim hf
  rw [finrank_top] at hdim
  exact ⟨Module.Finite.of_surjective (⊤ : Submodule K V).subtype
    (fun v => ⟨⟨v,trivial⟩,rfl⟩), hdim⟩

theorem exists_span [FiniteDimensional K V] {d : ℕ} (hd : finrank K V ≤ d) :
    ∃ b : Fin d → V, ∀ x : V, ∃ c : Fin d → K, ∑ i, c i • b i = x := by
  classical
  let e := Fin.castLE hd
  let b := finBasis K V
  let u := Function.extend e (fun i => b i) 0
  refine ⟨u,fun x => (Submodule.mem_span_range_iff_exists_fun K).mp ?_⟩
  have hle : Set.range (fun i => b i) ⊆ Set.range u := by
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,(Fin.castLE_injective hd).extend_apply _ _ _⟩
  exact Submodule.span_mono hle (by rw [b.span_eq]; trivial)
end
section
variable {K F V : Type} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    {R : Subalgebra K F} [IsDedekindDomain R] (D : Poles K R)

theorem dim_quot {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0)
    (hd : 0 < finrank K (R ⧸ I)) {z : R} (hz : z ≠ 0) (hij : I * J = Ideal.span {z})
    {x : F} (hx : x ≠ 0) {h : ℕ} (hx' : x ∈ D.sections J z h)
    (π : F →ₗ[K] V) (hπ : ∀ y, ∃ n, ∃ t ∈ D.sections J z n, π t = y)
    (hzero : ∀ n, ∀ t ∈ D.sections J z n, π (x*t) = 0) :
    FiniteDimensional K V ∧ finrank K V ≤ h * finrank K (R ⧸ I) := by
  let W := D.sections J z
  have hz' : z ∈ J := Ideal.mul_le_right (show z ∈ I*J by rw [hij]; exact Ideal.mem_span_singleton_self _)
  have hw : Monotone W := D.sections_mono hz hz'
  refine bounded_union (fun n => (W n).map π) (fun _ _ hab => Submodule.map_mono (hw hab))
    (fun n => Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (D.sections_finite J z n)).map π))
    hπ (k := 2*D.N+D.g+h) ?_
  intro n hn
  have hnm : n = h+(n-h) := (Nat.add_sub_of_le (by omega)).symm
  let m := n-h
  have hm : 2*D.N+D.g ≤ m * finrank K (R ⧸ I) := (show _ ≤ m by unfold m; omega).trans
    (Nat.le_mul_of_pos_right _ hd)
  have hn' : 2*D.N+D.g ≤ n * finrank K (R ⧸ I) := (show _ ≤ n by omega).trans
    (Nat.le_mul_of_pos_right _ hd)
  have := D.sections_finite J z m
  have := D.sections_finite J z n
  let q := π.domRestrict (W n)
  have hker : (W m).map (LinearMap.mul K F x) ≤ (LinearMap.ker q).map (W n).subtype := by
    rintro _ ⟨t,ht,rfl⟩
    have ht' : x*t ∈ W n := by
      rw [hnm]
      exact D.sections_product hx' ht
    exact ⟨⟨x*t,ht'⟩,hzero _ t ht,rfl⟩
  have hle := Submodule.finrank_mono hker
  have hmul : Function.Injective (LinearMap.mul K F x) := fun _ _ => mul_left_cancel₀ hx
  rw [← (Submodule.equivMapOfInjective _ hmul _).finrank_eq,Submodule.finrank_map_subtype_eq] at hle
  have hq := q.finrank_range_add_finrank_ker
  have hr : LinearMap.range q = (W n).map π := by
    ext v
    exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y.val,y.2,rfl⟩,by rintro ⟨t,ht,rfl⟩; exact ⟨⟨t,ht⟩,rfl⟩⟩
  rw [hr] at hq
  have he := D.sections_formula hi hj hz hij hm
  have he' := D.sections_formula hi hj hz hij hn'
  have hdim : n * finrank K (R ⧸ I) = h * finrank K (R ⧸ I) + m * finrank K (R ⧸ I) :=
    by rw [← add_mul,← show n = h + m from hnm]
  unfold W at *
  omega
end
end MO364658.Curve.Poles

namespace MO364658.Tube
open Module
section
variable {K F S : Type} [Field K] [Field F] [Algebra K F] [CommRing S] [Algebra K S]
    {R : Subalgebra K F} [IsDedekindDomain R] (D : Curve.Poles K R)

theorem quotient_spans {A : Subalgebra K F} {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0)
    (hd : 0 < finrank K (R ⧸ I)) {z : R} (hz : z ≠ 0) (hij : I * J = Ideal.span {z})
    (ha : ∀ x : F, x ∈ A ↔ ∃ n, x ∈ D.sections J z n)
    {x : A} (hx : x.val ≠ 0) {h : ℕ} (hx' : x.val ∈ D.sections J z h)
    (y : A ⧸ Ideal.span {x}) :
    SpansOver (algebraMap K (A ⧸ Ideal.span {x})) y (h * finrank K (R ⧸ I)) := by
  let Q := Ideal.span {x}
  let q := Ideal.Quotient.mkₐ K Q
  obtain ⟨g,hg⟩ := LinearMap.exists_extend (p := A.toSubmodule) q.toLinearMap
  have hmap : ∀ a : A, g a.val = q a := fun a => LinearMap.congr_fun hg a
  have hsur : ∀ y, ∃ n, ∃ t ∈ D.sections J z n, g t = y := by
    intro w
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨n,hn⟩ := (ha _).mp a.2
    exact ⟨n,a.val,hn,hmap a⟩
  have hzero : ∀ n, ∀ t ∈ D.sections J z n, g (x.val*t) = 0 := by
    intro n t ht
    let u : A := ⟨t,(ha t).mpr ⟨n,ht⟩⟩
    exact (hmap (x*u)).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_right x u)))
  obtain ⟨hf,hb⟩ := D.dim_quot hi hj hd hz hij hx hx' g hsur hzero
  obtain ⟨b,hb'⟩ := Curve.Poles.exists_span hb
  refine ⟨b,fun v => ?_⟩
  obtain ⟨c,hc⟩ := hb' v
  refine ⟨fun i => Polynomial.C (c i),?_⟩
  simpa only [Polynomial.eval₂_C,Algebra.smul_def] using hc

theorem ker_quotient {A : Type} [CommRing A] [Algebra K A] (π : S →ₐ[K] A)
    (hs : Function.Surjective π) (x : S) (I : Ideal S) (hk : RingHom.ker π ≤ I) :
    RingHom.ker ((Ideal.Quotient.mkₐ K (Ideal.span {π x})).comp π) ≤ Ideal.span {x} ⊔ I := by
  intro y hy
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk (Ideal.span {π x}) (π y) = 0 from hy))
  obtain ⟨w,rfl⟩ := hs z
  apply Ideal.mem_span_singleton_sup.mpr
  exact ⟨w,y-w*x,hk (by rw [RingHom.mem_ker,map_sub,map_mul,hz,mul_comm,sub_self]),by abel⟩

end

variable {p : ℕ} [Fact p.Prime] {S σ F : Type} [CommRing S] [Algebra ℚ_[p] S]
    [Algebra.FiniteType ℚ_[p] S] [Field F] [Algebra ℚ_[p] F]
    {R : Subalgebra ℚ_[p] F} [IsDedekindDomain R] (D : Curve.Poles ℚ_[p] R)

theorem degree_sections {A : Subalgebra ℚ_[p] F} {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0)
    (hd : 0 < finrank ℚ_[p] (R ⧸ I)) {z : R} (hz : z ≠ 0) (hij : I * J = Ideal.span {z})
    (ha : ∀ x : F, x ∈ A ↔ ∃ n, x ∈ D.sections J z n)
    (π : S →ₐ[ℚ_[p]] A) (hs : Function.Surjective π) (t : Option σ → S)
    (hk : RingHom.ker π ≤ Ideal.span (Set.range fun i => t (some i)))
    {x : S} (hx : (π x).val ≠ 0) {h : ℕ} (hx' : (π x).val ∈ D.sections J z h)
    (n : ℕ) (hcl : ClearIntegral p (unweighted p t x n)) :
    DegreeBound (unweighted p t x n) (h * finrank ℚ_[p] (R ⧸ I)) := by
  let q := Ideal.Quotient.mkₐ ℚ_[p] (Ideal.span {π x})
  have hq : Function.Surjective (q.comp π) := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b,rfl⟩ := hs a
    exact ⟨b,rfl⟩
  exact degree_curve _ hq t x (ker_quotient π hs x _ hk) n
    (quotient_spans D hi hj hd hz hij ha hx hx' _) hcl

end MO364658.Tube

namespace MO364658
section
variable {P Q S T : Type} [CommRing P] [CommRing Q] [CommRing S] [CommRing T]
    {p : ℕ} {u : Q →+* S}

theorem DiscOrder.post (h : DiscOrder p u) (e : S ≃+* T) :
    DiscOrder p (e.toRingHom.comp u) := by
  obtain ⟨d,B,φ,hs,hk,he⟩ := h
  let f := (B.equivMapOfInjective e.toRingHom e.injective).symm
  refine ⟨d,B.map e.toRingHom,φ.comp f.toRingHom,hs.comp f.surjective,
    ker_precomp_equiv _ _ f hk,?_⟩
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ((he y).mp hy).map _
  · obtain ⟨y,rfl⟩ := e.surjective x
    intro hy
    exact ⟨y,(he y).mpr (RingHom.IsIntegralElem.of_map (g := e.toRingHom) e.injective hy),rfl⟩

theorem clear_of_equiv {v : P →+* T} (a : P ≃+* Q) (e : S ≃+* T)
    (he : v = (e.toRingHom.comp u).comp a.toRingHom) (h : ClearIntegral p v) :
    ClearIntegral p u := by
  intro x
  obtain ⟨n,hn⟩ := h (e.toRingHom x)
  refine ⟨n,RingHom.IsIntegralElem.of_map (g := e.toRingHom) e.injective ?_⟩
  rw [map_mul,map_pow,map_natCast]
  rw [he] at hn
  exact RingHom.IsIntegralElem.of_comp hn
end

namespace Projective
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {A : Scheme.{0}} [IsIntegral A] {σ S : Type}
    [CommRing S] [Algebra ℚ_[p] S]
    {π : A ⟶ Spec (.of ℚ_[p])} {o : Spec (.of ℚ_[p]) ⟶ A}
    {ev : S →ₐ[ℚ_[p]] ℚ_[p]} {u : MvPolynomial σ ℤ_[p] →+* S}

structure Extension (π : A ⟶ Spec (.of ℚ_[p])) (o : Spec (.of ℚ_[p]) ⟶ A)
    (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (u : MvPolynomial σ ℤ_[p] →+* S) where
  I : Type
  finite : Finite I
  i : I
  c : Coords i ≃ σ
  D : System (π ≫ generic p) I
  e : S ≃+* Γ(A,D.V i)
  app : D.u i = (e.toRingHom.comp u).comp (renameEquiv ℤ_[p] c).toRingHom
  origin : o = Spec.map (CommRingCat.ofHom (ev.toRingHom.comp e.symm.toRingHom)) ≫
    (D.aff i).fromSpec

theorem Extension.clear [IsProper π] (E : Extension π o ev u) : ClearIntegral p u := by
  have := E.finite
  exact clear_of_equiv _ E.e E.app (E.D.clear E.i)

theorem Extension.model [IsProper π] [Smooth π] [GeometricallyIntegral π] (E : Extension π o ev u)
    (w : o ≫ π = 𝟙 _) (h : Tube.Certified p ev u) : HasModel π o := by
  have := E.finite
  obtain ⟨hi,hd,a,ha⟩ := h
  have hi' : Function.Injective (E.D.u E.i) := by
    rw [E.app]
    exact (E.e.injective.comp hi).comp (renameEquiv ℤ_[p] E.c).injective
  have hd' : DiscOrder p (E.D.u E.i) := by
    rw [E.app]
    exact (hd.post E.e).precomp _
  let v := ev.toRingHom.comp E.e.symm.toRingHom
  have hc : ∀ j, v (E.D.u E.i (X j)) = algebraMap ℤ_[p] ℚ_[p] ((a ∘ E.c) j) := by
    intro j
    rw [E.app]
    change ev (E.e.symm (E.e (u (renameEquiv ℤ_[p] E.c (X j))))) = _
    rw [E.e.symm_apply_apply,renameEquiv_apply,rename_X]
    exact ha _
  obtain ⟨Q⟩ := E.D.projection E.i hi' hd' v E.origin w (a ∘ E.c) hc
  exact Q.model
end Projective
end MO364658

namespace MO364658.Tube
open Filter
variable {p : ℕ} [Fact p.Prime] {S I J : Type} [CommRing S] [Algebra ℚ_[p] S]
    {t : Option I → S} {z : J → S} {m d : ℕ} {x : S}

theorem Liftable.perturb (h : Liftable p t z m x d)
    (hden : DenseAt p (generated (coeffs p S) t z)) (y : S) :
    ∀ᶠ l : ℕ in atTop, Liftable p t z m (x + (p : S)^(l+1) * y) d := by
  obtain ⟨P,b,hP,hb⟩ := h
  filter_upwards [hden.eventual y] with l hl
  let c : raised p t z m (fun _ => m) := ⟨_,generated_le_raised _ _ _ _ _ hl⟩
  refine ⟨P,b+c,hP,?_⟩
  rw [Subring.coe_add, show c.val = (p : S)^l * y from rfl,pow_succ',mul_assoc,mul_add]
  convert hb using 1
  abel

theorem avoid_one {T : Type} [CommRing T] [IsDomain T] [CharZero T] (p : ℕ) [Fact p.Prime]
    (x y : T) (h : x ≠ 0 ∨ y ≠ 0) :
    ∀ᶠ l : ℕ in atTop, x + (p : T)^(l+1) * y ≠ 0 := by
  by_cases ha : ∃ a : ℕ, x + (p : T)^(a+1) * y = 0
  · obtain ⟨a,ha⟩ := ha
    have hy : y ≠ 0 := by
      intro he
      rw [he,mul_zero,add_zero] at ha
      exact h.elim (fun e => e ha) (fun e => e he)
    filter_upwards [eventually_ne_atTop a] with l hl
    intro he
    have hp := mul_right_cancel₀ hy (add_left_cancel (he.trans ha.symm))
    rw [← Nat.cast_pow,← Nat.cast_pow,Nat.cast_inj] at hp
    exact hl (Nat.succ.inj ((pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective hp))
  · exact Eventually.of_forall (not_exists.mp ha)

end MO364658.Tube

namespace MO364658
open Filter Module
namespace Tube
section
variable {p : ℕ} [Fact p.Prime] {S σ J₀ : Type} [CommRing S] [Algebra ℚ_[p] S]
    {F E : Type} [Field F] [Algebra ℚ_[p] F]
    {B : Subalgebra ℚ_[p] F} [IsDedekindDomain B]
    {A : Subalgebra ℚ_[p] F} (D : Curve.Poles ℚ_[p] B)
    {I J : Ideal B} {z : B}
    (t : Option σ → S) (w : J₀ → S) (π : S →ₐ[ℚ_[p]] A)

def Represents (m : ℕ) (y : F) (Q : Polynomial (ZMod p)) : Prop :=
  ∃ (P : Polynomial ℤ_[p]) (b : raised p t w m (fun _ => m)), P.map PadicInt.toZMod = Q ∧
    y = (π (Polynomial.eval₂ (coeffs p S) (divide p m (t none)) P + p * b.val)).val

theorem represents_liftable (hk : RingHom.ker π ≤ Ideal.span (Set.range fun i => t (some i)))
    {m d : ℕ} {x : S} {P : Polynomial (ZMod p)}
    (h : Represents t w π m (π x).val P) (hd : d ≤ P.natDegree) : Liftable p t w m x d := by
  obtain ⟨Q,b,hQ,he⟩ := h
  refine ⟨Q,b,hQ.symm ▸ hd,hk ?_⟩
  rw [sub_sub,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact Subtype.ext he

def Lifts {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of ℚ_[p]))
    (o : Spec (.of ℚ_[p]) ⟶ X) (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (J : Ideal B) (z : B) : Prop :=
  ∀ᶠ h : ℕ in atTop, ∀ a : F, a ∈ D.sections J z h →
    ∃ x y : S, (π x).val = a ∧ (π y).val ∈ D.sections J z h ∧
      ∀ᶠ l : ℕ in atTop, ∀ n : ℕ,
        Nonempty (Projective.Extension f o ev (weighted p t (x + (p : S)^(l+1) * y) h n))

end

variable {p : ℕ} [Fact p.Prime] {S σ J₀ : Type} [CommRing S] [Algebra ℚ_[p] S]
    {F E : Type} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] [Field E]
    {B : Subalgebra ℚ_[p] F} [IsDedekindDomain B]
    {A : Subalgebra ℚ_[p] F} (D : Curve.Poles ℚ_[p] B)
    {I J : Ideal B} {z : B}
    (t : Option σ → S) (w : J₀ → S) (π : S →ₐ[ℚ_[p]] A)

variable [Algebra.FiniteType ℚ_[p] S]

set_option maxHeartbeats 1500000 in
theorem model_of_curve {X : Scheme.{0}} [IsIntegral X] {f : X ⟶ Spec (.of ℚ_[p])}
    [IsProper f] [Smooth f] [GeometricallyIntegral f] {o : Spec (.of ℚ_[p]) ⟶ X}
    (hfo : o ≫ f = 𝟙 _) (hi : I ≠ 0) (hj : J ≠ 0) (hd : 0 < finrank ℚ_[p] (B ⧸ I))
    (hz : z ≠ 0) (hij : I * J = Ideal.span {z})
    (ha : ∀ x : F, x ∈ A ↔ ∃ n, x ∈ D.sections J z n)
    (hs : Function.Surjective π)
    (hk : RingHom.ker π ≤ Ideal.span (Set.range fun i => t (some i)))
    (ev : S →ₐ[ℚ_[p]] ℚ_[p]) {m : ℕ} (hm : Ready ev t w m)
    (hden : DenseAt p (generated (coeffs p S) t w))
    (G : Curve.Reduction ℚ_[p] F (ZMod p) E)
    (hneg : ∀ a : G.O, a.val ∈ B → ∃ (Q : Polynomial (ZMod p)) (l : ℕ),
      Q.natDegree ≤ l ∧ G.ρ a * G.u Polynomial.X ^ l = G.u Q)
    (hpos : ∀ a : G.O, a.val ∈ A → ∃ Q : Polynomial (ZMod p),
      G.ρ a = G.u Q ∧ Represents t w π m a.val Q)
    (hL : Lifts D t π f o ev J z) : HasModel f o := by
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 hL
  obtain ⟨h,hh,hh',a,ha',Q,hQ,hdeg⟩ := D.high_degree G hi hj hd hz hij hneg
    (fun n a h => by
      obtain ⟨Q,hQ,_⟩ := hpos a ((ha _).mpr ⟨n,h⟩)
      exact ⟨Q,hQ⟩) k₀
  have hn : 0 < h * finrank ℚ_[p] (B ⧸ I) := Nat.mul_pos hh' hd
  have hne : a.val ≠ 0 := by
    intro h0
    have h1 : a = 0 := Subtype.ext h0
    rw [h1,map_zero] at hQ
    have h2 : Q = 0 := G.inj (hQ.symm.trans (map_zero _).symm)
    rw [h2,Polynomial.natDegree_zero] at hdeg
    exact hn.not_ge hdeg
  obtain ⟨Q',hQ',hr⟩ := hpos a ((ha _).mpr ⟨h,ha'⟩)
  obtain rfl : Q' = Q := G.inj (hQ'.symm.trans hQ)
  obtain ⟨x,y,hx,hy,he⟩ := hk₀ h hh _ ha'
  rw [← hx] at hr hne ha'
  have hl := represents_liftable t w π hk hr hdeg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  obtain ⟨l,hl',hne',he'⟩ := ((hl.perturb hden y).and
    ((avoid_one p (π x).val (π y).val (.inl hne)).and he)).exists
  let b := x + (p : S)^(l+1) * y
  have hb : (π b).val = (π x).val + (p : F)^(l+1) * (π y).val := by
    change (A.val.comp π) b = _
    simp only [b,map_add,map_mul,map_pow,map_natCast]
    rfl
  have hb' : (π b).val ∈ D.sections J z h := by
    rw [hb]
    apply Submodule.add_mem _ ha'
    simpa only [Algebra.smul_def,map_pow,map_natCast] using
      (D.sections J z h).smul_mem ((p : ℚ_[p])^(l+1)) hy
  obtain ⟨n,hn'⟩ := (hm b _ hn hl').exists
  obtain ⟨ext⟩ := he' (n+1)
  have hcl : ClearIntegral p (unweighted p t b (n+1)) := by
    intro r
    obtain ⟨j,hj'⟩ := ext.clear r
    exact ⟨j,RingHom.IsIntegralElem.of_comp hj'⟩
  exact ext.model hfo (hn' h hh' (degree_sections D hi hj hd hz hij ha π hs t hk
    (hb ▸ hne' : (π b).val ≠ 0) hb' _ hcl) ext.clear)

end Tube
end MO364658

namespace MO364658.Tube
open Filter
variable {p : ℕ} [Fact p.Prime] {S I J : Type} [CommRing S] [Algebra ℚ_[p] S]
    (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (t : I → S) (z : J → S)

theorem near_one (ht : ∀ i, ev (t i) = 0) (hz : ∀ j, ev (z j) = 0)
    (hden : DenseAt p (generated (coeffs p S) t z)) (a : S) (ha : ev a = 1) :
    ∀ᶠ m : ℕ in atTop, ∃ b : raised p t z m (fun _ => m), a = 1 + (p : S) * b.val := by
  let C := generated (coeffs p S) t z
  obtain ⟨n,hn⟩ := hden (a-1)
  let x : C := ⟨_,hn⟩
  have hx : x ∈ centre ev.toRingHom C := by
    change ev ((p : S)^n * (a-1)) = 0
    rw [map_mul,map_sub,ha,map_one,sub_self,mul_zero]
  have hp : IsUnit (p : S) := by
    have h : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simpa using (isUnit_iff_ne_zero.mpr h).map (algebraMap ℚ_[p] S)
  filter_upwards [eventually_gt_atTop n] with m hm
  let B := raised p t z m (fun _ => m)
  have hle : C ≤ B := generated_le_raised _ _ _ _ _
  have he := raised_shrink ev t z ht hz m (fun _ => m) (fun _ => le_rfl)
    (Ideal.mem_map_of_mem (Subring.inclusion hle) hx)
  obtain ⟨b,_,hb⟩ := Ideal.mem_span_singleton_mul.mp he
  have he' := congrArg B.subtype hb
  rw [map_mul,map_pow,map_natCast] at he'
  change (p : S)^m*b.val = (p : S)^n*(a-1) at he'
  refine ⟨(p:B)^(m-(n+1))*b,?_⟩
  rw [← sub_eq_iff_eq_add',show ((p:B)^(m-(n+1))*b).val = (p:S)^(m-(n+1)) * b.val from by
    change B.subtype ((p:B)^(m-(n+1))*b) = _; rw [map_mul,map_pow,map_natCast]; rfl]
  apply (hp.pow n).mul_left_cancel
  rw [← he',← mul_assoc,← pow_succ,← mul_assoc,← pow_add,Nat.add_sub_of_le hm]

end MO364658.Tube

namespace MO364658.Tube
open Filter MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {S A I J : Type} [CommRing S] [Algebra ℚ_[p] S]
    [CommRing A] [Algebra ℚ_[p] A] (π : S →ₐ[ℚ_[p]] A) (t : Option I → S) (w : J → S)

def curveOrder (m : ℕ) :=
  raised p (fun _ : Unit => π (t none)) (π ∘ w) m (fun _ => m)

theorem curveOrder_image (m : ℕ) :
    curveOrder π t w m ≤ (raised p t w m (fun _ => m)).map π.toRingHom := by
  let B := raised p t w m (fun _ => m)
  apply Subring.closure_le.mpr
  rintro _ (⟨a,rfl⟩|⟨_,rfl⟩|⟨j,rfl⟩)
  · exact ⟨_,mem_gen.1 a,π.commutes _⟩
  · exact ⟨_,mem_gen.2.1 none,map_smul π _ _⟩
  · exact ⟨_,mem_gen.2.2 j,map_smul π _ _⟩

theorem curve_dense (hs : Function.Surjective π) (ht : ∀ i, π (t (some i)) = 0)
    (hden : DenseAt p (generated (coeffs p S) t w)) :
    DenseAt p (generated (coeffs p A) (fun _ : Unit => π (t none)) (π ∘ w)) := by
  let B := generated (coeffs p A) (fun _ : Unit => π (t none)) (π ∘ w)
  have h : generated (coeffs p S) t w ≤ B.comap π.toRingHom := by
    apply Subring.closure_le.mpr
    rintro _ (⟨a,rfl⟩|⟨(_|i),rfl⟩|⟨j,rfl⟩)
    · change π (algebraMap ℚ_[p] S _) ∈ B
      rw [π.commutes]
      exact mem_gen.1 a
    · exact mem_gen.2.1 ()
    · change π (t (some i)) ∈ B
      rw [ht]; exact B.zero_mem
    · exact mem_gen.2.2 j
  intro x
  obtain ⟨y,rfl⟩ := hs x
  obtain ⟨n,hn⟩ := hden y
  have he : π ((p:S)^n*y) ∈ B := h hn
  rw [map_mul,map_pow,map_natCast] at he
  exact ⟨n,he⟩

theorem curve_square (f : A →ₐ[ℚ_[p]] ℚ_[p]) (ev : S →ₐ[ℚ_[p]] ℚ_[p])
    (h : f.comp π = ev) (hw : ∀ j, w j ∈ RingHom.ker ev ^ 2) :
    ∀ j, (π ∘ w) j ∈ RingHom.ker f ^ 2 := by
  have he : (RingHom.ker ev).map π.toRingHom ≤ RingHom.ker f := by
    subst ev
    exact Ideal.map_le_iff_le_comap.mpr (fun _ hx => hx)
  intro j
  have hm := Ideal.mem_map_of_mem π.toRingHom (hw j)
  rw [Ideal.map_pow] at hm
  exact pow_le_pow_left' he 2 hm

end
end MO364658.Tube

namespace MO364658.Tube
open Filter MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A J : Type} [CommRing A] [Algebra ℚ_[p] A]

def line (a : A) (z : J → A) (m : ℕ) := raised p (fun _ : Unit => a) z m (fun _ => m)

def lineT (a : A) (z : J → A) (m : ℕ) : line (p := p) a z m :=
  ⟨divide p m a, mem_gen.2.1 ()⟩

def lineC (a : A) (z : J → A) (m : ℕ) : ℤ_[p] →+* line (p := p) a z m :=
  (coeffs p A).codRestrict _ mem_gen.1

theorem line_poly [Finite J] [IsDomain A] (ev : A →ₐ[ℚ_[p]] ℚ_[p]) (a : A) (z : J → A)
    (ha : ev a = 0) (hz : ∀ j, z j ∈ RingHom.ker ev ^ 2)
    (hpar : Parameters ev.toRingHom (fun _ : Unit => a))
    (hden : DenseAt p (generated (coeffs p A) (fun _ : Unit => a) z)) :
    ∀ᶠ m : ℕ in atTop, ∃ φ : line (p := p) a z m →+* Polynomial (ZMod p),
      RingHom.ker φ = Ideal.span {(p : line (p := p) a z m)} ∧
      φ.comp (lineC (p := p) a z m) = Polynomial.C.comp PadicInt.toZMod ∧
      φ (lineT (p := p) a z m) = Polynomial.X := by
  filter_upwards [raised_poly ev (fun _ : Unit => a) z (fun _ => ha) hz hpar hden] with m hm
  obtain ⟨ψ,_,hk,hc⟩ := hm (fun _ => m) (fun _ => le_rfl)
  let e := uniqueAlgEquiv (ZMod p) Unit
  refine ⟨e.toRingHom.comp ψ,?_,?_,?_⟩
  · refine Eq.trans ?_ hk
    ext b
    exact (map_eq_zero_iff e.toRingHom e.injective)
  · apply RingHom.ext
    intro c
    have h := RingHom.congr_fun hc (C c)
    erw [RingHom.comp_apply,map_C,raisedMap,genMap,eval₂Hom_C] at h
    change e (ψ (lineC (p := p) a z m c)) = Polynomial.C (PadicInt.toZMod c)
    rw [show ψ (lineC (p := p) a z m c) = _ from h]
    exact e.commutes _
  · have h := RingHom.congr_fun hc (X ())
    erw [RingHom.comp_apply,map_X,raisedMap,genMap,eval₂Hom_X'] at h
    change e (ψ (lineT (p := p) a z m)) = _
    rw [show ψ (lineT (p := p) a z m) = _ from h]
    exact eval₂_X _ _ _

theorem line_repr (a : A) (z : J → A) (m : ℕ)
    (φ : line (p := p) a z m →+* Polynomial (ZMod p))
    (hk : RingHom.ker φ = Ideal.span {(p : line (p := p) a z m)})
    (hc : φ.comp (lineC (p := p) a z m) = Polynomial.C.comp PadicInt.toZMod)
    (ht : φ (lineT (p := p) a z m) = Polynomial.X) (b : line (p := p) a z m) :
    ∃ (P : Polynomial ℤ_[p]) (w : line (p := p) a z m), P.map PadicInt.toZMod = φ b ∧
      b.val = Polynomial.eval₂ (coeffs p A) (divide p m a) P + p*w.val := by
  obtain ⟨P,hP⟩ := Polynomial.map_surjective _
    (ZMod.ringHom_surjective (PadicInt.toZMod (p := p))) (φ b)
  let y := Polynomial.eval₂ (lineC (p := p) a z m) (lineT (p := p) a z m) P
  have hy : b-y ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    unfold y
    rw [Polynomial.hom_eval₂,hc,ht]
    exact hP.symm
  rw [hk,Ideal.mem_span_singleton] at hy
  obtain ⟨w,hw⟩ := hy
  refine ⟨P,w,hP,?_⟩
  have he : b = y + p*w := sub_eq_iff_eq_add'.mp hw
  change (line (p := p) a z m).subtype b = _
  rw [he,map_add,map_mul,map_natCast]
  unfold y
  rw [Polynomial.hom_eval₂]
  rfl
end
end MO364658.Tube

namespace MO364658.Curve
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {R A : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}

def Value (ev : A →ₐ[K] K) (x : F) (c : K) : Prop :=
  ∃ a b : A, ev b ≠ 0 ∧ x * b.val = a.val ∧ ev a = c * ev b

namespace Value
variable {x y : F} {c d : K}

theorem unique (h : Value ev x c) (h' : Value ev x d) : c = d := by
  obtain ⟨a,b,hb,he,ha⟩ := h
  obtain ⟨u,v,hv,hf,hu⟩ := h'
  have hh : a*v = u*b := Subtype.ext (by
    rw [Subalgebra.coe_mul,Subalgebra.coe_mul,← he,← hf,mul_right_comm])
  have heq := congrArg ev hh
  rw [map_mul,map_mul,ha,hu,mul_assoc,mul_assoc,mul_comm (ev v)] at heq
  exact mul_right_cancel₀ (mul_ne_zero hb hv) heq

theorem regular (ev : A →ₐ[K] K) (x : A) : Value ev x.val (ev x) :=
  ⟨x,1,by simp,by simp,by simp⟩

theorem const (ev : A →ₐ[K] K) (c : K) : Value ev (algebraMap K F c) c :=
  ⟨algebraMap K A c,1,by simp,by rw [Subalgebra.coe_one,mul_one]; rfl,by simp⟩

theorem zero (ev : A →ₐ[K] K) : Value ev 0 0 := by simpa using const ev 0

theorem mul (h : Value ev x c) (h' : Value ev y d) : Value ev (x*y) (c*d) := by
  obtain ⟨a,b,hb,he,ha⟩ := h
  obtain ⟨u,v,hv,hf,hu⟩ := h'
  refine ⟨a*u,b*v,by rw [map_mul]; exact mul_ne_zero hb hv,?_,?_⟩
  · rw [Subalgebra.coe_mul,Subalgebra.coe_mul,mul_mul_mul_comm,he,hf]
  · rw [map_mul,map_mul,ha,hu,mul_mul_mul_comm]

theorem sub (h : Value ev x c) (h' : Value ev y d) : Value ev (x-y) (c-d) := by
  obtain ⟨a,b,hb,he,ha⟩ := h
  obtain ⟨u,v,hv,hf,hu⟩ := h'
  refine ⟨a*v-u*b,b*v,by rw [map_mul]; exact mul_ne_zero hb hv,?_,?_⟩
  · rw [Subalgebra.coe_mul,Subalgebra.coe_sub,Subalgebra.coe_mul,Subalgebra.coe_mul,
      sub_mul,← mul_assoc,he,mul_comm b.val,← mul_assoc y,hf]
  · rw [map_sub,map_mul,map_mul,map_mul,ha,hu]; ring

theorem pow (h : Value ev x c) (n : ℕ) : Value ev (x^n) (c^n) := by
  induction n with
  | zero => simpa using const ev 1
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem smul (h : Value ev x c) (d : K) : Value ev (d • x) (d*c) := by
  rw [Algebra.smul_def]; exact (const ev d).mul h

end Value

def PoleAt (R : Subalgebra K F) (ev : A →ₐ[K] K) (t : A) : Prop :=
  ev t = 0 ∧ ∀ x : R, x ≠ 0 → ∃ c : K, c ≠ 0 ∧ Value ev (x.val * t.val ^ pole K x) c

namespace PoleAt
variable (ht : PoleAt R ev t)
include ht

theorem at_ge {n : ℕ} {x : R} (h : pole K x ≤ n) :
    ∃ c, Value ev (x.val * t.val ^ n) c := by
  by_cases hx : x = 0
  · exact ⟨0,by rw [hx,Subalgebra.coe_zero,zero_mul]; exact Value.zero _⟩
  obtain ⟨c,_,hc⟩ := ht.2 x hx
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,← mul_assoc]
  exact ⟨_,hc.mul ((Value.regular ev t).pow m)⟩

theorem lower {n : ℕ} {x : R} {c : K} (h : Value ev (x.val * t.val ^ n) c)
    (hx : x ≠ 0) : pole K x ≤ n ∧ (c = 0 ↔ pole K x < n) := by
  obtain ⟨a,ha,he⟩ := ht.2 x hx
  rcases lt_trichotomy (pole K x) n with hlt|heq|hlt
  · refine ⟨hlt.le,iff_of_true ?_ hlt⟩
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hm,Nat.add_assoc,pow_add,← mul_assoc] at h
    rw [h.unique (he.mul ((Value.regular ev t).pow _)),ht.1,zero_pow (by omega),mul_zero]
  · rw [heq] at he
    exact ⟨heq.le,iff_of_false ((h.unique he).symm ▸ ha) (not_lt_of_ge heq.ge)⟩
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hm,Nat.add_assoc,pow_add,← mul_assoc] at he
    exact (ha (by rw [he.unique (h.mul ((Value.regular ev t).pow _)),ht.1,
      zero_pow (by omega),mul_zero])).elim

theorem cancel {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (he : pole K x = pole K y) :
    ∃ c : K, x - c • y = 0 ∨ pole K (x - c • y) < pole K x := by
  obtain ⟨a,ha,he1⟩ := ht.2 x hx
  obtain ⟨b,hb,he2⟩ := ht.2 y hy
  rw [← he] at he2
  refine ⟨a/b,or_iff_not_imp_left.mpr fun h => ?_⟩
  have hv : Value ev ((x - (a/b) • y).val * t.val ^ pole K x) 0 := by
    change Value ev ((x.val - (a/b) • y.val) * t.val ^ pole K x) 0
    rw [sub_mul,smul_mul_assoc]
    simpa only [div_mul_cancel₀ _ hb,sub_self] using he1.sub (he2.smul (a/b))
  exact (ht.lower hv h).2.mp rfl

end PoleAt
end MO364658.Curve

namespace MO364658.Curve
noncomputable section
variable {K F E : Type} [NontriviallyNormedField K] [Field F] [Algebra K F] [Field E]

structure Place (K F E : Type) [NontriviallyNormedField K] [Field F] [Algebra K F] [Field E] where
  O : Subring F
  ρ : O →+* E
  base : ∀ c : K, ‖c‖ ≤ 1 → ∃ a : O, a.val = algebraMap K F c ∧ (‖c‖ < 1 → ρ a = 0)
  factor : ∀ x : F, ∃ (c : K) (a : O), ρ a ≠ 0 ∧ x = c • a.val

namespace Place
variable (V : Place K F E)

def size (x : F) : ℝ := ‖(V.factor x).choose‖

theorem compare (c d : K) (a b : V.O) (ha : V.ρ a ≠ 0)
    (he : c • a.val = d • b.val) : ‖c‖ ≤ ‖d‖ := by
  by_contra! h
  have hc : 0 < ‖c‖ := (norm_nonneg _).trans_lt h
  have ht : ‖d/c‖ < 1 := by rw [norm_div]; exact (div_lt_one hc).mpr h
  obtain ⟨s,hs,hr⟩ := V.base _ ht.le
  have ha' : a = s*b := by
    refine Subtype.ext ?_
    rw [Subring.coe_mul,hs,← Algebra.smul_def]
    apply smul_right_injective F (norm_pos_iff.mp hc)
    dsimp only
    rw [he,smul_smul,mul_div_cancel₀ _ (norm_pos_iff.mp hc)]
  exact ha (by rw [ha',map_mul,hr ht,zero_mul])

theorem bound (c : K) (a : V.O) : V.size (c • a.val) ≤ ‖c‖ := by
  obtain ⟨b,hb,he⟩ := (V.factor (c • a.val)).choose_spec
  exact V.compare _ c b a hb he.symm

theorem exact_size (c : K) (a : V.O) (ha : V.ρ a ≠ 0) : V.size (c • a.val) = ‖c‖ := by
  obtain ⟨b,_,he⟩ := (V.factor (c • a.val)).choose_spec
  exact (V.bound c a).antisymm (V.compare c _ a b ha he)

theorem nn (x : F) : 0 ≤ V.size x := norm_nonneg _

theorem zero : V.size 0 = 0 := by
  simpa using V.exact_size 0 1 (by simp)

theorem zero_iff (x : F) : V.size x = 0 ↔ x = 0 := by
  obtain ⟨c,a,ha,rfl⟩ := V.factor x
  rw [V.exact_size c a ha,norm_eq_zero,smul_eq_zero]
  have hh : a.val ≠ 0 := fun h => ha (by rw [show a = 0 from Subtype.ext h,map_zero])
  simp [hh]

theorem mul (x y : F) : V.size (x*y) = V.size x * V.size y := by
  obtain ⟨c,a,ha,rfl⟩ := V.factor x
  obtain ⟨d,b,hb,rfl⟩ := V.factor y
  rw [V.exact_size c a ha,V.exact_size d b hb,← norm_mul,
    show (c • a.val)*(d • b.val) = (c*d) • (a*b).val from by
      rw [smul_mul_assoc,mul_smul_comm,smul_smul]; rfl]
  exact V.exact_size _ _ (by rw [map_mul]; exact mul_ne_zero ha hb)

theorem add_of_le (x y : F) (h : V.size y ≤ V.size x) :
    V.size (x+y) ≤ V.size x := by
  obtain ⟨c,a,ha,rfl⟩ := V.factor x
  obtain ⟨d,b,hb,rfl⟩ := V.factor y
  rw [V.exact_size c a ha,V.exact_size d b hb] at h
  rw [V.exact_size c a ha]
  by_cases hc : c = 0
  · rw [hc,zero_smul,zero_add,V.exact_size _ _ hb]
    exact hc ▸ h
  obtain ⟨s,hs,_⟩ := V.base (d/c) (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hc)).mpr h)
  have he : c • (a+s*b).val = c • a.val + d • b.val := by
    rw [Subring.coe_add,Subring.coe_mul,hs,← Algebra.smul_def,smul_add,
      smul_smul,mul_div_cancel₀ _ hc]
  rw [← he]
  exact V.bound _ _

theorem ultra : IsNonarchimedean V.size := by
  intro x y
  rcases le_total (V.size y) (V.size x) with h|h
  · exact (V.add_of_le x y h).trans (le_max_left _ _)
  · rw [add_comm]; exact (V.add_of_le y x h).trans (le_max_right _ _)

def abs : AbsoluteValue F ℝ where
  toFun := V.size
  map_mul' := V.mul
  nonneg' := V.nn
  eq_zero' := V.zero_iff
  add_le' _ _ := V.ultra.add_le V.nn

abbrev alg : letI := V.abs.toNormedField; NormedAlgebra K F :=
  letI := V.abs.toNormedField
  { (inferInstance : Algebra K F) with
    norm_smul_le c x := by
      rw [Algebra.smul_def,norm_mul]
      have h : ‖algebraMap K F c‖ = ‖c‖ := by
        change V.size _ = _
        simpa [Algebra.smul_def] using V.exact_size c 1 (by simp)
      rw [h] }

theorem mem_iff (x : F) : x ∈ V.O ↔ V.size x ≤ 1 := by
  constructor
  · intro h
    simpa using V.bound 1 ⟨x,h⟩
  obtain ⟨c,a,ha,rfl⟩ := V.factor x
  rw [V.exact_size c a ha]
  intro h
  obtain ⟨b,hb,_⟩ := V.base c h
  rw [Algebra.smul_def,← hb]
  exact V.O.mul_mem b.2 a.2

theorem ker_iff (x : V.O) : V.ρ x = 0 ↔ V.size x.val < 1 := by
  obtain ⟨c,a,ha,he⟩ := V.factor x.val
  have h := (V.mem_iff _).mp x.2
  rw [he,V.exact_size c a ha] at h ⊢
  obtain ⟨b,hb,hb'⟩ := V.base c h
  have hx : x = b*a := Subtype.ext (by rw [he,Subring.coe_mul,hb,Algebra.smul_def])
  rw [hx,map_mul,mul_eq_zero,or_iff_left ha]
  refine ⟨fun hz => h.lt_of_ne ?_,hb'⟩
  intro h1
  obtain ⟨d,hd,_⟩ := V.base c⁻¹ (by rw [norm_inv,h1,inv_one])
  have hc : c ≠ 0 := norm_ne_zero_iff.mp (h1.symm ▸ one_ne_zero)
  have hu : b*d = 1 := Subtype.ext (by rw [Subring.coe_mul,hb,hd,← map_mul,mul_inv_cancel₀ hc,
    map_one,Subring.coe_one])
  exact zero_ne_one (α := E) (by rw [← map_one V.ρ,← hu,map_mul,hz,zero_mul])

end Place
end
end MO364658.Curve

namespace MO364658.Curve.Place
open Polynomial
variable {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Algebra ℚ_[p] F] [Field E]
    (V : Place ℚ_[p] F E) (u : (ZMod p)[X] →+* E)

theorem constant (c : ℚ_[p]) (hc : ‖c‖ ≤ 1) :
    ∃ (z : V.O) (k : ZMod p), z.val = algebraMap ℚ_[p] F c ∧ V.ρ z = u (C k) := by
  let d : ℤ_[p] := ⟨c,hc⟩
  obtain ⟨n,_,hn⟩ := PadicInt.exists_mem_range d
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,← PadicInt.norm_lt_one_iff_dvd,
    PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast] at hn
  obtain ⟨a,ha,ha'⟩ := V.base _ hn.le
  refine ⟨a + n,n,?_,?_⟩
  · change V.O.subtype (a+n) = _
    rw [map_add,map_natCast,show V.O.subtype a = _ from ha,map_sub,map_natCast,sub_add_cancel]
  · rw [map_add,map_natCast,ha' hn,zero_add,map_natCast,map_natCast]

theorem lift_constant (a : ZMod p) :
    ∃ (c : ℚ_[p]) (d : V.O), algebraMap ℚ_[p] F c = d.val ∧ V.ρ d = u (C a) := by
  refine ⟨a.val,a.val,?_,?_⟩
  · change _ = V.O.subtype (a.val : V.O)
    rw [map_natCast,map_natCast]
  · have h := congrArg (u.comp C) (ZMod.natCast_zmod_val a)
    rw [map_natCast] at h
    exact (map_natCast V.ρ a.val).trans h

end MO364658.Curve.Place

namespace MO364658.Curve
open Polynomial
variable {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Algebra ℚ_[p] F] [Field E]
    {R A : Subalgebra ℚ_[p] F} {ev : A →ₐ[ℚ_[p]] ℚ_[p]} {t : A}
    (V : Place ℚ_[p] F E) (u : (ZMod p)[X] →+* E)

def Monomial (R : Subalgebra ℚ_[p] F) (d : ℕ) : Prop :=
  ∃ (r : R) (z : V.O), r ≠ 0 ∧ pole ℚ_[p] r = d ∧ z.val = r.val ∧ V.ρ z * u X ^ d = 1

def Negative (x : V.O) (d : ℕ) : Prop :=
  ∃ Q : (ZMod p)[X], Q.natDegree ≤ d ∧ V.ρ x * u X ^ d = u Q

def Smaller (x : V.O) (d : ℕ) : Prop :=
  ∃ Q : (ZMod p)[X], Q.natDegree ≤ d ∧ V.ρ x * u X ^ d = u Q ∧ constantCoeff Q = 0

theorem Smaller.shift {x : V.O} {d : ℕ}
    (h : ∀ (e : ℕ), e < d → ∀ (r : R), r ≠ 0 → pole ℚ_[p] r = e →
      ∀ w : V.O, w.val = r.val → Negative V u w e)
    (r : R) (he : x.val = r.val) (hr : r = 0 ∨ pole ℚ_[p] r < d) : Smaller V u x d := by
  rcases hr with hz|hl
  · have he' : x = 0 := Subtype.ext (by rw [he,hz]; rfl)
    exact ⟨0,by simp,by simp [he'],by simp⟩
  by_cases hz : r = 0
  · have he' : x = 0 := Subtype.ext (by rw [he,hz]; rfl)
    exact ⟨0,by simp,by simp [he'],by simp⟩
  obtain ⟨P,hP,hP'⟩ := h _ hl r hz rfl x he
  let k := d - pole ℚ_[p] r
  have hk : k ≠ 0 := by unfold k; omega
  refine ⟨P*X^k,natDegree_mul_le.trans ?_,?_,?_⟩
  · rw [natDegree_X_pow]; unfold k; omega
  · rw [map_mul,map_pow,← hP',mul_assoc,← pow_add,show pole ℚ_[p] r+k=d by unfold k; omega]
  · rw [map_mul,map_pow,show constantCoeff (X : (ZMod p)[X]) = 0 from coeff_X_zero,zero_pow hk,mul_zero]

theorem Smaller.impossible (hu : Function.Injective u) {x : V.O} {d : ℕ}
    (h : Smaller V u x d) (he : V.ρ x * u X^d = -1) : False := by
  obtain ⟨Q,_,hQ,hz⟩ := h
  have hh : Q = -1 := hu (by rw [map_neg,map_one,← hQ,he])
  rw [hh,map_neg,map_one] at hz
  exact neg_ne_zero.mpr one_ne_zero hz

theorem Smaller.add_monomial {x y : V.O} {d : ℕ} (a : ZMod p)
    (h : Smaller V u (x-y) d) (he : V.ρ y * u X^d = u (C a)) : Negative V u x d := by
  obtain ⟨Q,hQ,hQ',_⟩ := h
  refine ⟨Q+C a,(natDegree_add_le _ _).trans (max_le hQ (by simp)),?_⟩
  rw [map_add,← hQ',← he,map_sub,sub_mul,sub_add_cancel]

end MO364658.Curve

namespace MO364658.Curve
open Polynomial
variable {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Algebra ℚ_[p] F] [Field E]
    {R A : Subalgebra ℚ_[p] F} {ev : A →ₐ[ℚ_[p]] ℚ_[p]} {t : A}
    (V : Place ℚ_[p] F E) (u : (ZMod p)[X] →+* E)

namespace PoleAt
variable (ht : PoleAt R ev t)
include ht
theorem smul_lt {x : R} {d : ℕ} (h : x = 0 ∨ pole ℚ_[p] x < d) (a : ℚ_[p]) :
    a • x = 0 ∨ pole ℚ_[p] (a • x) < d := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have hx : x ≠ 0 := fun he => hn (by rw [he,smul_zero])
  obtain ⟨c,_,he⟩ := ht.2 x hx
  have he' : Value ev ((a • x).val * t.val ^ pole ℚ_[p] x) (a*c) := by
    change Value ev ((a • x.val) * _) _
    rw [smul_mul_assoc]
    exact he.smul a
  exact (ht.lower he' hn).1.trans_lt (h.resolve_left hx)

set_option maxHeartbeats 800000 in
theorem negative (hu : Function.Injective u)
    (hm : ∀ r : R, r ≠ 0 → Monomial V u R (pole ℚ_[p] r)) (d : ℕ) :
    ∀ (r : R), r ≠ 0 → pole ℚ_[p] r = d →
      ∀ x : V.O, x.val = r.val → Negative V u x d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r hr he x hx
    obtain ⟨s,y,hs,he',hy,hv⟩ := hm r hr
    rw [he] at he' hv
    obtain ⟨c,hc⟩ := ht.cancel hr hs (he.trans he'.symm)
    rw [he] at hc
    have hle : ‖c‖ ≤ 1 := by
      by_contra! h
      have h1 : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
      have hc' : c ≠ 0 := by intro h0; simp [h0] at h; exact zero_le_one.not_gt h
      obtain ⟨b,hb,hb'⟩ := V.base _ h1.le
      have heq : (b*x-y).val = (c⁻¹ • (r - c • s)).val := by
        change b.val * x.val - y.val = _
        rw [hb,hx,hy,← Algebra.smul_def,smul_sub,inv_smul_smul₀ hc']
        rfl
      have hsmall := Smaller.shift V u ih _ heq (ht.smul_lt hc _)
      exact Smaller.impossible V u hu hsmall (by
        rw [map_sub,map_mul,hb' h1,zero_mul,zero_sub,neg_mul,hv])
    obtain ⟨b,a,hb,hb'⟩ := V.constant u c hle
    refine Smaller.add_monomial V u (y := b*y) a (Smaller.shift V u ih _ ?_ hc) ?_
    · change x.val - b.val * y.val = _
      rw [hb,hx,hy,← Algebra.smul_def]
      rfl
    · rw [map_mul,mul_assoc,hv,mul_one,hb']

theorem nonpositive (hu : Function.Injective u)
    (hm : ∀ r : R, r ≠ 0 → Monomial V u R (pole ℚ_[p] r)) (x : V.O) (hx : x.val ∈ R) :
    ∃ (Q : (ZMod p)[X]) (l : ℕ), Q.natDegree ≤ l ∧ V.ρ x * u X ^ l = u Q := by
  by_cases h0 : x = 0
  · exact ⟨0,0,by simp,by simp [h0]⟩
  let r : R := ⟨_,hx⟩
  have hr : r ≠ 0 := fun h => h0 (Subtype.ext (congrArg R.val h))
  obtain ⟨P,hP,hP'⟩ := ht.negative V u hu hm _ r hr rfl x rfl
  exact ⟨P,_,hP,hP'⟩

end PoleAt
end MO364658.Curve

namespace MO364658.Curve
open Polynomial Filter Module

namespace Poles
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] (D : Poles K R)
theorem exists_pole {d : ℕ} (hd : D.N < d) : ∃ x : R, x ≠ 0 ∧ pole K x = d := by
  have hlt : D.L (d-1) < D.L d := by
    refine lt_of_le_of_ne (D.mono (Nat.sub_le _ _)) ?_
    intro he
    have h1 := D.stable _ (show D.N ≤ d-1 by omega)
    rw [he] at h1
    have h2 := D.stable d hd.le
    omega
  obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt hlt
  have hn : x ≠ 0 := fun h => hx' (by rw [h]; exact Submodule.zero_mem _)
  rw [D.mem hn] at hx hx'
  exact ⟨x,hn,by omega⟩
end Poles

variable {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Algebra ℚ_[p] F] [Field E]
    {R A : Subalgebra ℚ_[p] F} {ev : A →ₐ[ℚ_[p]] ℚ_[p]} {t : A}
    (V : Place ℚ_[p] F E) (u : (ZMod p)[X] →+* E)

theorem Place.inv_mem {a : V.O} (ha : V.ρ a ≠ 0) : a.val⁻¹ ∈ V.O := by
  apply (V.mem_iff _).mpr
  have hs : V.size a.val = 1 := ((V.mem_iff _).mp a.2).antisymm
    (le_of_not_gt (mt (V.ker_iff a).mpr ha))
  have he : V.abs a.val = 1 := hs
  change V.abs (a.val⁻¹) ≤ 1
  rw [map_inv₀,he,inv_one]

theorem Monomial.mul [IsDedekindDomain R] (D : Poles ℚ_[p] R) {d e : ℕ}
    (h : Monomial V u R d) (h' : Monomial V u R e) : Monomial V u R (d+e) := by
  obtain ⟨x,a,hx,he,ha,ha'⟩ := h
  obtain ⟨y,b,hy,hf,hb,hb'⟩ := h'
  refine ⟨x*y,a*b,mul_ne_zero hx hy,by rw [D.mul hx hy,he,hf],?_,?_⟩
  · rw [Subring.coe_mul,ha,hb]; rfl
  · rw [map_mul,pow_add,mul_mul_mul_comm,ha',hb',one_mul]

theorem Monomial.all [IsDedekindDomain R] (D : Poles ℚ_[p] R)
    (h : ∀ d ≤ 2 * (D.N+1), (∃ x : R, x ≠ 0 ∧ pole ℚ_[p] x = d) → Monomial V u R d)
    (d : ℕ) (hd : ∃ x : R, x ≠ 0 ∧ pole ℚ_[p] x = d) : Monomial V u R d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d ≤ 2 * (D.N+1)
    · exact h d he hd
    have h1 := h (D.N+1) (by omega) (D.exists_pole (by omega))
    have h2 := ih (d-(D.N+1)) (by omega) (D.exists_pole (by omega))
    simpa only [Nat.add_sub_of_le (by omega : D.N+1 ≤ d)] using Monomial.mul V u D h1 h2

end MO364658.Curve

namespace MO364658.Curve
open Filter Polynomial
variable {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Algebra ℚ_[p] F] [Field E]
    {R A : Subalgebra ℚ_[p] F} {ev : A →ₐ[ℚ_[p]] ℚ_[p]} {t : A}
    (V : Place ℚ_[p] F E) (u : (ZMod p)[X] →+* E)

theorem Value.scaled {x : F} {c : ℚ_[p]} (h : Value ev x c) (hc : c ≠ 0) :
    ∃ a b : A, ev a = 1 ∧ ev b = 1 ∧ (c⁻¹ • x) * b.val = a.val := by
  obtain ⟨a,b,hb,he,ha⟩ := h
  refine ⟨(c*ev b)⁻¹ • a,(ev b)⁻¹ • b,?_,?_,?_⟩
  · rw [map_smul,ha,smul_eq_mul,inv_mul_cancel₀ (mul_ne_zero hc hb)]
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hb]
  · change (c⁻¹ • x) * ((ev b)⁻¹ • b.val) = (c * ev b)⁻¹ • a.val
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv,he]

theorem Monomial.of_equation (hu : Function.Injective u)
    (r : R) (hr : r ≠ 0) (z a b : V.O)
    (ha : V.ρ a = 1) (hb : V.ρ b = 1) (hz : V.ρ z = u X)
    (he : r.val * z.val ^ pole ℚ_[p] r * b.val = a.val) :
    Monomial V u R (pole ℚ_[p] r) := by
  let w := z ^ pole ℚ_[p] r * b
  have hw : V.ρ w ≠ 0 := by
    unfold w
    rw [map_mul,hb,mul_one,map_pow,hz]
    exact pow_ne_zero _ ((map_ne_zero_iff u hu).mpr X_ne_zero)
  have hw' : w.val ≠ 0 := fun h => hw (by rw [show w = 0 from Subtype.ext h,map_zero])
  have he' : r.val * w.val = a.val := by
    rw [← he,mul_assoc]; rfl
  have hr' : r.val ∈ V.O := by
    rw [← mul_inv_cancel_right₀ hw' r.val,he']
    exact V.O.mul_mem a.2 (V.inv_mem hw)
  let y : V.O := ⟨r.val,hr'⟩
  have e : y*w = a := Subtype.ext he'
  have h := congrArg V.ρ e
  refine ⟨r,y,hr,rfl,rfl,?_⟩
  unfold w at h
  rwa [map_mul,ha,map_mul,hb,mul_one,map_pow,hz] at h

theorem PoleAt.scale (ht : PoleAt R ev t) (r : R) (hr : r ≠ 0) (c : ℚ_[p]) (hc : c ≠ 0) :
    pole ℚ_[p] (c • r) = pole ℚ_[p] r := by
  obtain ⟨a,ha,h⟩ := ht.2 _ hr
  have hv : Value ev ((c • r).val*t.val ^ pole ℚ_[p] r) (c*a) := by
    change Value ev ((c • r.val)*_) _
    rw [smul_mul_assoc]
    exact h.smul _
  obtain ⟨hl,he⟩ := ht.lower hv (smul_ne_zero hc hr)
  exact hl.antisymm (not_lt.mp (mt he.mpr (mul_ne_zero hc ha)))

theorem PoleAt.prepare (ht : PoleAt R ev t) (x : R) (hx : x ≠ 0) :
    ∃ a b : A, ev a = 1 ∧ ev b = 1 ∧ ∀ c : ℚ_[p], c ≠ 0 →
      ∃ r : R, r ≠ 0 ∧ pole ℚ_[p] r = pole ℚ_[p] x ∧
        r.val * (c • t.val) ^ pole ℚ_[p] r * b.val = a.val := by
  obtain ⟨d,hd,he⟩ := ht.2 x hx
  obtain ⟨a,b,ha,hb,he'⟩ := he.scaled hd
  refine ⟨a,b,ha,hb,fun c hc => ?_⟩
  let l := d⁻¹ / c ^ pole ℚ_[p] x
  have hl : l ≠ 0 := div_ne_zero (inv_ne_zero hd) (pow_ne_zero _ hc)
  refine ⟨l • x,smul_ne_zero hl hx,ht.scale x hx l hl,?_⟩
  rw [ht.scale x hx l hl]
  change (l • x.val) * (c • t.val) ^ pole ℚ_[p] x * b.val = _
  rw [_root_.smul_pow,smul_mul_assoc,mul_smul_comm,smul_smul,
    show l * c ^ pole ℚ_[p] x = d⁻¹ from div_mul_cancel₀ _ (pow_ne_zero _ hc),he']

end MO364658.Curve

namespace MO364658.Curve
open Filter Polynomial
variable {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Algebra ℚ_[p] F] [Field E]
    {R A : Subalgebra ℚ_[p] F} {ev : A →ₐ[ℚ_[p]] ℚ_[p]} {t : A}
    (u : (ZMod p)[X] →+* E) (W : ℕ → Subring A)

def Near (B : Subring A) (a : A) : Prop :=
  ∃ b : B, a = 1 + (p : A) * b.val

def Compatible (B : Subring A) (t : A) (u : (ZMod p)[X] →+* E)
    (V : Place ℚ_[p] F E) : Prop :=
  (∀ b : B, b.val.val ∈ V.O) ∧
    ∃ (c : ℚ_[p]) (z : V.O), c ≠ 0 ∧ z.val = c • t.val ∧ V.ρ z = u X

include u in
theorem Near.lift {B : Subring A} {a : A} (h : Near B a)
    (V : Place ℚ_[p] F E) (hw : ∀ b : B, b.val.val ∈ V.O) :
    ∃ y : V.O, y.val = a.val ∧ V.ρ y = 1 := by
  obtain ⟨b,rfl⟩ := h
  let v : V.O := ⟨_,hw b⟩
  have hp : (p : E) = 0 := by
    have he := congrArg u (CharP.cast_eq_zero ((ZMod p)[X]) p)
    rwa [map_natCast,map_zero] at he
  refine ⟨1 + p * v,?_,by rw [map_add,map_mul,map_one,map_natCast,hp,zero_mul,add_zero]⟩
  change V.O.subtype (1+p*v) = A.val (1+p*b.val)
  rw [map_add,map_one,map_mul,map_natCast,map_add,map_one,map_mul,map_natCast]
  rfl

variable [IsDedekindDomain R] (D : Poles ℚ_[p] R)

include D in
theorem PoleAt.eventual (ht : PoleAt R ev t) (hu : Function.Injective u)
    (hn : ∀ a : A, ev a = 1 → ∀ᶠ m : ℕ in atTop, Near (W m) a) :
    ∀ᶠ m : ℕ in atTop, ∀ V : Place ℚ_[p] F E, Compatible (W m) t u V →
      ∀ x : V.O, x.val ∈ R → ∃ (Q : (ZMod p)[X]) (l : ℕ),
        Q.natDegree ≤ l ∧ V.ρ x * u X ^ l = u Q := by
  let k := 2*(D.N+1)+1
  have hall : ∀ d : Fin k, ∀ᶠ m : ℕ in atTop, ∀ V : Place ℚ_[p] F E, Compatible (W m) t u V →
      (∃ x : R, x ≠ 0 ∧ pole ℚ_[p] x = d.val) → Monomial V u R d.val := by
    intro d
    by_cases hd : ∃ x : R, x ≠ 0 ∧ pole ℚ_[p] x = d.val
    · obtain ⟨x,hx,hx'⟩ := hd
      obtain ⟨a,b,ha,hb,h⟩ := ht.prepare x hx
      filter_upwards [hn a ha,hn b hb] with m ha' hb'
      rintro V ⟨hw,c,z,hc,hz,hz'⟩ _
      obtain ⟨v,hv,hv'⟩ := Near.lift u ha' V hw
      obtain ⟨w,hw,hw'⟩ := Near.lift u hb' V hw
      obtain ⟨r,hr,he,he'⟩ := h c hc
      rw [← hx',← he]
      exact Monomial.of_equation V u hu r hr z v w hv' hw' hz' (by rw [hz,hv,hw,he'])
    · exact Eventually.of_forall (fun _ _ _ h => (hd h).elim)
  filter_upwards [eventually_all.mpr hall] with m hm
  intro V hc
  refine ht.nonpositive V u hu (fun r hr => Monomial.all V u D ?_ _ ⟨r,hr,rfl⟩)
  intro d hd
  exact hm ⟨d,Nat.lt_succ_of_le hd⟩ V hc

end MO364658.Curve

namespace MO364658.Gauss
noncomputable section
variable {B F E : Type} [CommRing B] [Field F] [Field E] (ι : B →+* F) (φ : B →+* E)

def loc : Subring F where
  carrier := {x | ∃ a b : B, φ b ≠ 0 ∧ x * ι b = ι a}
  zero_mem' := ⟨0,1,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp⟩
  neg_mem' := by
    rintro x ⟨a,b,hb,h⟩
    exact ⟨-a,b,hb,by rw [neg_mul,h,map_neg]⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,h⟩ ⟨c,d,hd,h'⟩
    refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [map_add,map_mul,map_mul,map_mul,add_mul,← mul_assoc,h,mul_comm (ι b),
      ← mul_assoc y,h']
  mul_mem' := by
    rintro x y ⟨a,b,hb,h⟩ ⟨c,d,hd,h'⟩
    refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [map_mul,map_mul,mul_mul_mul_comm,h,h']

def into : B →+* loc ι φ := ι.codRestrict _ fun b => ⟨b,1,by simp,by simp⟩

def value (x : loc ι φ) : E :=
  φ (x.property.choose) / φ (x.property.choose_spec.choose)

variable {ι}

theorem value_mul (hi : Function.Injective ι) (x : loc ι φ)
    (a b : B) (he : x.val * ι b = ι a) : value ι φ x * φ b = φ a := by
  let c := x.property.choose
  let d := x.property.choose_spec.choose
  obtain ⟨hd,h⟩ := x.property.choose_spec.choose_spec
  have e : c*b = a*d := hi (by
    rw [map_mul,map_mul,← he,show ι c = x.val * ι d from h.symm,mul_right_comm])
  change φ c / φ d * φ b = _
  rw [div_mul_eq_mul_div,← map_mul,e,map_mul,mul_div_cancel_right₀ _ hd]

def reduce (hi : Function.Injective ι) : loc ι φ →+* E where
  toFun := value ι φ
  map_zero' := by simpa using value_mul φ hi 0 0 1 (by simp)
  map_one' := by simpa using value_mul φ hi 1 1 1 (by simp)
  map_add' := by
    intro x y
    obtain ⟨a,b,hb,h⟩ := x.property
    obtain ⟨c,d,hd,h'⟩ := y.property
    have h1 := value_mul φ hi (x+y) (a*d+c*b) (b*d) (by
      rw [Subring.coe_add,map_add,map_mul,map_mul,map_mul,add_mul,← mul_assoc,h,
        mul_comm (ι b),← mul_assoc y.val,h'])
    apply mul_right_cancel₀ (mul_ne_zero hb hd)
    rw [map_mul,map_add,map_mul,map_mul] at h1
    rw [h1,add_mul,← mul_assoc,value_mul φ hi x _ _ h,mul_comm (φ b),
      ← mul_assoc (value ι φ y),value_mul φ hi y _ _ h']
  map_mul' := by
    intro x y
    obtain ⟨a,b,hb,h⟩ := x.property
    obtain ⟨c,d,hd,h'⟩ := y.property
    have h1 := value_mul φ hi (x*y) (a*c) (b*d) (by
      rw [Subring.coe_mul,map_mul,map_mul,mul_mul_mul_comm,h,h'])
    apply mul_right_cancel₀ (mul_ne_zero hb hd)
    rw [map_mul,map_mul] at h1
    rw [h1,mul_mul_mul_comm (value ι φ x),value_mul φ hi x _ _ h,value_mul φ hi y _ _ h']

theorem reduce_into (hi : Function.Injective ι) (b : B) :
    reduce φ hi (into ι φ b) = φ b := by
  change value ι φ (into ι φ b) = φ b
  simpa only [map_one,mul_one] using value_mul φ hi (into ι φ b) b 1 (by rw [map_one,mul_one]; rfl)

end
end MO364658.Gauss

namespace MO364658.Gauss
noncomputable section

variable {B F E : Type} [CommRing B] [IsDomain B] [WfDvdMonoid B]
    [Field F] [Field E] {ι : B →+* F} (φ : B →+* E) (hi : Function.Injective ι)
    {p : ℕ} [Fact p.Prime] [algF : Algebra ℚ_[p] F]

include algF in
theorem factor_unit (hk : RingHom.ker φ = Ideal.span {(p : B)}) (x : B) (hx : x ≠ 0) :
    ∃ (n : ℕ) (a : B), φ a ≠ 0 ∧ ι x = (p : F)^n * ι a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  have hp : (p : B) ≠ 0 := by
    intro he
    have h := congrArg ι he
    rw [map_natCast,map_zero,Nat.cast_eq_zero] at h
    exact (Fact.out : p.Prime).ne_zero h
  have hp' : Prime (p : B) := (Ideal.span_singleton_prime hp).mp (hk ▸ RingHom.ker_isPrime φ)
  obtain ⟨a,he,hn⟩ := (FiniteMultiplicity.of_prime_left hp' hx).exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity (p : B) x,a,?_,?_⟩
  · intro ha
    exact hn (Ideal.mem_span_singleton.mp (hk ▸ RingHom.mem_ker.mpr ha))
  · exact (congrArg ι he).trans (by rw [map_mul,map_pow,map_natCast])

include hi in
theorem factor_all (hk : RingHom.ker φ = Ideal.span {(p : B)})
    (hf : ∀ x : F, ∃ a b : B, b ≠ 0 ∧ x * ι b = ι a)
    (x : F) : ∃ (c : ℚ_[p]) (y : loc ι φ), reduce φ hi y ≠ 0 ∧ x = c • y.val := by
  by_cases hx : x = 0
  · exact ⟨0,1,by simp,by rw [zero_smul,hx]⟩
  obtain ⟨a,b,hb,he⟩ := hf x
  have hb' := (map_ne_zero_iff ι hi).mpr hb
  have ha : a ≠ 0 := fun h => mul_ne_zero hx hb' (he.trans (by rw [h,map_zero]))
  obtain ⟨m,u,hu,h1⟩ := factor_unit (ι := ι) φ hk a ha
  obtain ⟨n,v,hv,h2⟩ := factor_unit (ι := ι) φ hk b hb
  have hv' : ι v ≠ 0 := (map_ne_zero_iff ι hi).mpr (fun h => hv (by rw [h,map_zero]))
  have hr : ι u / ι v * ι v = ι u := div_mul_cancel₀ _ hv'
  let y : loc ι φ := ⟨ι u / ι v,u,v,hv,hr⟩
  refine ⟨(p : ℚ_[p])^m / (p : ℚ_[p])^n,y,?_,?_⟩
  · intro h
    have h3 : reduce φ hi y * φ v = φ u := value_mul φ hi y u v hr
    exact hu (by rw [← h3,h,zero_mul])
  · apply mul_right_cancel₀ hb'
    rw [he,h1,h2,Algebra.smul_def,map_div₀,map_pow,map_pow,map_natCast,
      mul_mul_mul_comm (a := _ / _) (b := y.val),show y.val * ι v = ι u from hr,
      div_mul_cancel₀ _ (left_ne_zero_of_mul (h2 ▸ hb' : (p : F)^n * ι v ≠ 0))]

omit [WfDvdMonoid B] [IsDomain B] in
theorem base_mem (ι : B →+* F) (h : ∀ c : ℤ_[p], ∃ x : B,
      ι x = algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] c))
    (hi : Function.Injective ι) (hk : RingHom.ker φ = Ideal.span {(p : B)})
    (c : ℚ_[p]) (hc : ‖c‖ ≤ 1) :
    ∃ x : loc ι φ, x.val = algebraMap ℚ_[p] F c ∧ (‖c‖ < 1 → reduce φ hi x = 0) := by
  let u : ℤ_[p] := ⟨c,hc⟩
  obtain ⟨x,hx⟩ := h u
  refine ⟨into ι φ x,hx,fun hlt => ?_⟩
  obtain ⟨d,hd⟩ := (PadicInt.norm_lt_one_iff_dvd u).mp hlt
  obtain ⟨y,hy⟩ := h d
  rw [reduce_into,← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  exact ⟨y,hi (by rw [map_mul,map_natCast,hy,hx,hd,map_mul,map_mul,map_natCast,map_natCast])⟩

def place (hk : RingHom.ker φ = Ideal.span {(p : B)})
    (hf : ∀ x : F, ∃ a b : B, b ≠ 0 ∧ x * ι b = ι a)
    (hc : ∀ c : ℤ_[p], ∃ x : B,
      ι x = algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] c)) : Curve.Place ℚ_[p] F E :=
  ⟨loc ι φ,reduce φ hi,base_mem φ ι hc hi hk,factor_all φ hi hk hf⟩

end
end MO364658.Gauss

namespace MO364658.Tube
open Filter MvPolynomial

theorem noetherian_generated {S I J O : Type} [CommRing O] [CommRing S] [IsNoetherianRing O]
    [Finite I] [Finite J] (a : O →+* S) (t : I → S) (z : J → S) :
    IsNoetherianRing (generated a t z) := by
  let B := generated a t z
  let u := eval₂Hom a (Sum.elim t z)
  have he : B = u.range := by
    apply le_antisymm
    · apply Subring.closure_le.mpr
      rintro _ (⟨c,rfl⟩|⟨i,rfl⟩|⟨j,rfl⟩)
      · exact ⟨C c,eval₂Hom_C _ _ _⟩
      · exact ⟨X (.inl i),eval₂Hom_X' _ _ _⟩
      · exact ⟨X (.inr j),eval₂Hom_X' _ _ _⟩
    rintro _ ⟨P,rfl⟩
    induction P using MvPolynomial.induction_on with
    | C c => rw [show u (C c) = a c from eval₂Hom_C _ _ _]; exact mem_gen.1 _
    | add x y hx hy => rw [map_add]; exact B.add_mem hx hy
    | mul_X x i hx =>
      rw [map_mul,show u (X i) = _ from eval₂Hom_X' _ _ _]
      exact B.mul_mem hx (Sum.rec (motive := fun i => Sum.elim t z i ∈ B)
        mem_gen.2.1 mem_gen.2.2 i)
  change IsNoetherianRing B
  rw [he]
  exact isNoetherianRing_of_surjective _ _ u.rangeRestrict u.rangeRestrict_surjective

section
variable {S F E : Type} [CommRing S] [IsDomain S] [Field F] [Field E]
    {B : Subring S} {ι : S →+* F} (hi : Function.Injective ι)
    {p : ℕ} (hp : (p : S) ≠ 0) (hden : DenseAt p B)
include hi hp hden

omit hi in
theorem dense_fractions (hf : ∀ x : F, ∃ a b : S, b ≠ 0 ∧ x * ι b = ι a)
    (x : F) : ∃ a b : B, b ≠ 0 ∧ x * (ι.comp B.subtype) b = (ι.comp B.subtype) a := by
  obtain ⟨a,b,hb,he⟩ := hf x
  obtain ⟨n,ha',hb'⟩ := ((hden.eventual a).and (hden.eventual b)).exists
  refine ⟨⟨_,ha'⟩,⟨_,hb'⟩,fun h => mul_ne_zero (pow_ne_zero _ hp) hb (congrArg B.subtype h),?_⟩
  change x * ι ((p : S)^n * b) = ι ((p : S)^n * a)
  rw [map_mul,map_mul,mul_left_comm,he]

theorem loc_intersection {φ : B →+* E} (hk : RingHom.ker φ = Ideal.span {(p : B)})
    (x : S) (hx : ι x ∈ Gauss.loc (ι.comp B.subtype) φ) : x ∈ B := by
  obtain ⟨a,b,hb,he⟩ := hx
  have he' : x * b.val = a.val := hi ((map_mul _ _ _).trans he)
  obtain ⟨n,hn⟩ := hden x
  induction n with
  | zero => simpa only [pow_zero,one_mul] using hn
  | succ n ih =>
    apply ih
    let c : B := ⟨(p : S)^(n+1) * x,hn⟩
    have hc : c * b = (p : B)^(n+1) * a := B.subtype_injective (by
      rw [map_mul,map_mul,map_pow,map_natCast]
      change (p : S)^(n+1) * x * b.val = (p : S)^(n+1) * a.val
      rw [mul_assoc,he'])
    have hc' : c ∈ RingHom.ker φ := by
      apply RingHom.mem_ker.mpr
      apply (mul_eq_zero.mp (show φ c * φ b = 0 from ?_)).resolve_right hb
      rw [← map_mul]
      apply RingHom.mem_ker.mp
      rw [hk,Ideal.mem_span_singleton,hc]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero n)) _
    rw [hk,Ideal.mem_span_singleton] at hc'
    obtain ⟨d,hd⟩ := hc'
    have heq := congrArg B.subtype hd
    rw [map_mul,map_natCast] at heq
    change (p : S)^(n+1) * x = (p : S) * d.val at heq
    rw [pow_succ',mul_assoc] at heq
    rw [mul_left_cancel₀ hp heq]
    exact d.2

end
end MO364658.Tube

namespace MO364658.Tube
open Curve Filter Polynomial
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Field F] [Algebra ℚ_[p] F] [Field E]
    {A : Subalgebra ℚ_[p] F} (u : (ZMod p)[X] →+* E)

set_option maxHeartbeats 1000000 in
theorem line_place [Finite J] (hu : Function.Injective u)
    (hf : ∀ x : F, ∃ a b : A, b ≠ 0 ∧ x * b.val = a.val)
    (ev : A →ₐ[ℚ_[p]] ℚ_[p]) (a : A) (z : J → A)
    (ha : ev a = 0) (hz : ∀ j, z j ∈ RingHom.ker ev ^ 2)
    (hpar : Parameters ev.toRingHom (fun _ : Unit => a))
    (hden : DenseAt p (generated (coeffs p A) (fun _ : Unit => a) z)) :
    ∀ᶠ m : ℕ in atTop, ∃ V : Place ℚ_[p] F E, Compatible (line (p := p) a z m) a u V ∧
      ∀ x : V.O, x.val ∈ A → ∃ (P : Polynomial ℤ_[p]) (w : line (p := p) a z m),
        V.ρ x = u (P.map PadicInt.toZMod) ∧
        x.val = (Polynomial.eval₂ (coeffs p A) (divide p m a) P + (p : A) * w.val : A).val := by
  filter_upwards [line_poly ev a z ha hz hpar hden] with m hm
  obtain ⟨φ,hk,hc,ht⟩ := hm
  let B := line (p := p) a z m
  have : IsNoetherianRing B := noetherian_generated _ _ _
  have : WfDvdMonoid B := IsNoetherianRing.wfDvdMonoid
  let ι := A.val.toRingHom.comp B.subtype
  let ψ := u.comp φ
  have hi : Function.Injective ι := (show Function.Injective A.val.toRingHom from fun _ _ h => Subtype.ext h).comp B.subtype_injective
  have hk' : RingHom.ker ψ = Ideal.span {(p : B)} := by
    refine Eq.trans ?_ hk
    ext b
    exact map_eq_zero_iff u hu
  have hpc : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp : (p : A) ≠ 0 := by
    intro h
    exact hpc (by simpa using congrArg ev h)
  have hd : DenseAt p B := by
    intro y
    obtain ⟨n,hn⟩ := hden y
    exact ⟨n,generated_le_raised _ _ _ _ _ hn⟩
  have hf' : ∀ x : F, ∃ c d : B, d ≠ 0 ∧ x * ι d = ι c :=
    dense_fractions (ι := A.val.toRingHom) hp hd hf
  let V := Gauss.place ψ hi hk' hf' (fun c => ⟨lineC (p := p) a z m c,rfl⟩)
  let j : B →+* V.O := Gauss.into ι ψ
  have hj : ∀ b : B, V.ρ (j b) = u (φ b) := Gauss.reduce_into ψ hi
  refine ⟨V,⟨fun b => (j b).2,((p : ℚ_[p]) ^ m)⁻¹,j (lineT (p := p) a z m),
    inv_ne_zero (pow_ne_zero _ hpc),rfl,by rw [hj,ht]⟩,?_⟩
  intro x hx
  let y : A := ⟨_,hx⟩
  have hy : y ∈ B := loc_intersection (ι := A.val.toRingHom) (fun _ _ h => Subtype.ext h) hp hd hk' y x.2
  let b : B := ⟨_,hy⟩
  have he : x = j b := Subtype.ext rfl
  obtain ⟨P,w,hP,hw⟩ := line_repr a z m φ hk hc ht b
  refine ⟨P,w,by rw [he,hj,hP],?_⟩
  exact congrArg A.val hw

end MO364658.Tube

namespace MO364658.Curve.Place
open Polynomial
variable {K F E k : Type} [NontriviallyNormedField K] [Field F] [Algebra K F] [Field E]
    [Field k] (V : Place K F E)

noncomputable def red (u : k[X] →+* E) (hu : Function.Injective u)
    (lift : ∀ a : k, ∃ (c : K) (d : V.O), algebraMap K F c = d.val ∧ V.ρ d = u (C a)) :
    letI := V.abs.toNormedField
    letI := V.alg
    Reduction K F k E := by
  letI := V.abs.toNormedField
  letI := V.alg
  refine ⟨V.O,V.mem_iff,V.ρ,V.ker_iff,u,hu,lift,?_⟩
  intro x hx
  obtain ⟨c,a,ha,rfl⟩ := V.factor x
  have hc : c ≠ 0 := fun h => hx (by rw [h,zero_smul])
  refine ⟨c⁻¹,?_⟩
  rw [inv_smul_smul₀ hc]
  change V.size _ = _
  simpa using V.exact_size 1 a ha

end MO364658.Curve.Place

namespace MO364658.Tube
open Filter Module Curve
variable {p : ℕ} [Fact p.Prime] {S σ J₀ : Type} [CommRing S] [Algebra ℚ_[p] S]
    {F : Type} [Field F] [Algebra ℚ_[p] F] {B : Subalgebra ℚ_[p] F} [IsDedekindDomain B]
    {A : Subalgebra ℚ_[p] F} (D : Poles ℚ_[p] B)
    {I J : Ideal B} {z : B}
    (t : Option σ → S) (w : J₀ → S) (π : S →ₐ[ℚ_[p]] A)

theorem repr_on_line {m : ℕ} {P : Polynomial ℤ_[p]} {x : F}
    (b : line (p := p) (π (t none)) (π ∘ w) m)
    (he : x = (Polynomial.eval₂ (coeffs p A) (divide p m (π (t none))) P + (p : A)*b.val : A).val) :
    Represents t w π m x (P.map PadicInt.toZMod) := by
  obtain ⟨y,hy,hy'⟩ := curveOrder_image π t w m b.2
  refine ⟨P,⟨_,hy⟩,rfl,?_⟩
  have hc : π.toRingHom.comp (coeffs p S) = coeffs p A := RingHom.ext (fun _ => π.commutes _)
  rw [he]
  apply congrArg (Subtype.val : A → F)
  change _ = π.toRingHom (_ + (p:S)*y)
  rw [map_add,Polynomial.hom_eval₂,hc,map_mul,map_natCast,hy',
    show π.toRingHom (divide p m (t none)) = divide p m (π (t none)) from map_smul π _ _]

variable [Finite σ] [Finite J₀] [Algebra.FiniteType ℚ_[p] S] [IsDomain S]
    {X : Scheme.{0}} [IsIntegral X] {f : X ⟶ Spec (.of ℚ_[p])}
    [IsProper f] [Smooth f] [GeometricallyIntegral f] {o : Spec (.of ℚ_[p]) ⟶ X}

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4000 in
theorem model_algebraic (hfo : o ≫ f = 𝟙 _)
    (hi : I ≠ 0) (hj : J ≠ 0) (hd : 0 < finrank ℚ_[p] (B ⧸ I))
    (hz : z ≠ 0) (hij : I * J = Ideal.span {z})
    (ha : ∀ x : F, x ∈ A ↔ ∃ n, x ∈ D.sections J z n)
    (hs : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span (Set.range fun i => t (some i)))
    (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (ht : ∀ i, ev (t i) = 0)
    (hw : ∀ j, w j ∈ RingHom.ker ev ^ 2)
    (hpar : Parameters ev.toRingHom t)
    (hden : DenseAt p (generated (coeffs p S) t w))
    (hf : ∀ x : F, ∃ a b : A, b ≠ 0 ∧ x * b.val = a.val)
    (v : A →ₐ[ℚ_[p]] ℚ_[p]) (hv : v.comp π = ev)
    (hp : PoleAt B v (π (t none)))
    (hpar' : Parameters v.toRingHom (fun _ : Unit => π (t none)))
    (hL : Lifts D t π f o ev J z) : HasModel f o := by
  let E := FractionRing (Polynomial (ZMod p))
  let u := algebraMap (Polynomial (ZMod p)) E
  have hu : Function.Injective u := IsFractionRing.injective _ _
  let a := π (t none)
  have ht' : ∀ i, π (t (some i)) = 0 := fun i => RingHom.mem_ker.mp
    (hk.ge (Ideal.subset_span (Set.mem_range_self i)))
  have hw' := curve_square π w v ev hv hw
  have hw0 : ∀ j, v ((π ∘ w) j) = 0 := fun j =>
    Ideal.pow_le_self (by decide : 2 ≠ 0) (hw' j)
  have hden' := curve_dense π t w hs ht' hden
  let W := line (p := p) a (π ∘ w)
  have hn : ∀ b : A, v b = 1 → ∀ᶠ m : ℕ in atTop, Near (W m) b :=
    near_one v (fun _ : Unit => a) (π ∘ w) (fun _ => hp.1) hw0 hden'
  have hpos := line_place u hu hf v a (π ∘ w) hp.1 hw' hpar' hden'
  have hneg := hp.eventual u W D hu hn
  obtain ⟨m,hm,hn',V,hV,hr⟩ := ((certify ev t w ht hw hpar hden).and (hneg.and hpos)).exists
  let := V.abs.toNormedField
  let := V.alg
  have : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm V.ultra
  let G := V.red u hu (V.lift_constant u)
  refine model_of_curve D t w π hfo hi hj hd hz hij ha hs hk.le ev hm hden G (hn' V hV) ?_ hL
  intro x hx
  obtain ⟨P,b,hP,hb⟩ := hr x hx
  exact ⟨P.map PadicInt.toZMod,hP,repr_on_line t w π b hb⟩

end MO364658.Tube

namespace MO364658.Tube
open MvPolynomial
variable {K S A I : Type} [Field K] [CommRing S] [Algebra K S] [CommRing A] [Algebra K A]

omit [Algebra K S] in
theorem specialize_jet (f : MvPolynomial (Option I) K →+* S)
    (g : MvPolynomial (Option I) K →+* MvPolynomial Unit K)
    (L : Ideal S) (ha : ∀ x : S, approx f L x)
    (h : ∀ i, g (X (some i)) = 0)
    (x : S) (hx : x ∈ Ideal.span (Set.range fun i => f (X (some i)))) :
    ∃ P, g P = 0 ∧ x - f P ∈ L := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact ⟨_,h i,by rw [sub_self]; exact L.zero_mem⟩
  | zero => exact ⟨0,map_zero _,by rw [map_zero,sub_zero]; exact L.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨P,hP,hx'⟩ := hx
    obtain ⟨Q,hQ,hy'⟩ := hy
    exact ⟨P+Q,by rw [map_add,hP,hQ,add_zero],by rw [map_add,add_sub_add_comm]; exact L.add_mem hx' hy'⟩
  | smul r x _ hx =>
    obtain ⟨P,hP,hx'⟩ := hx
    obtain ⟨Q,hQ⟩ := ha r
    refine ⟨Q*P,by rw [map_mul,hP,mul_zero],?_⟩
    rw [smul_eq_mul,map_mul,show r*x-f Q*f P=(r-f Q)*x+f Q*(x-f P) by ring]
    exact L.add_mem (L.mul_mem_right _ hQ) (L.mul_mem_left _ hx')

set_option maxHeartbeats 800000 in
theorem Parameters.curve {ev : S →ₐ[K] K} {t : Option I → S} (ht : Parameters ev.toRingHom t)
    (ha : ∀ x : S, approx (eval₂Hom (algebraMap K S) t) (RingHom.ker ev ^ 2) x)
    (π : S →ₐ[K] A) (hs : Function.Surjective π)
    (hk : RingHom.ker π ≤ Ideal.span (Set.range fun i => t (some i)))
    (v : A →ₐ[K] K) (hv : v.comp π = ev) :
    Parameters v.toRingHom (fun _ : Unit => π (t none)) := by
  let f := eval₂Hom (algebraMap K S) t
  let g := eval₂Hom C (fun i : Option I => Option.elim i (X () : MvPolynomial Unit K) (fun _ => 0))
  let w := rename (fun _ : Unit => (none : Option I)) (R := K)
  have hg : ∀ i, g (X (some i)) = 0 := by intro i; simp [g]
  have hw : g.comp w.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp [g,w]
  have hπ : π.toRingHom.comp (f.comp w.toRingHom) =
      eval₂Hom (algebraMap K A) (fun _ : Unit => π (t none)) := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp [f,w]
  have hle : (idealOfVars (Option I) K).map g ≤ idealOfVars Unit K := by
    rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨(_|i),rfl⟩
    · change g (X none) ∈ idealOfVars Unit K
      simp only [g,eval₂Hom_X',Option.elim_none]
      exact Ideal.subset_span (Set.mem_range_self ())
    · change g (X (some i)) ∈ idealOfVars Unit K
      rw [hg]; exact Ideal.zero_mem _
  have he : (RingHom.ker ev).map π.toRingHom = RingHom.ker v.toRingHom := by
    subst ev
    exact Ideal.map_comap_of_surjective π.toRingHom hs (RingHom.ker v)
  intro n P hP
  rw [← hπ,← he,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective π.toRingHom hs] at hP
  obtain ⟨x,hx,hx'⟩ := hP
  have hk' : f (w P) - x ∈ Ideal.span (Set.range fun i => f (X (some i))) := by
    simp only [f,eval₂Hom_X']
    apply hk
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact hx'.symm
  obtain ⟨Q,hQ,hQ'⟩ := specialize_jet f g _ (approx_all _ _ ha n) hg _ hk'
  have hmem : f (w P - Q) ∈ RingHom.ker ev ^ n := by
    rw [map_sub,← sub_add_cancel (f (w P)) x,add_sub_right_comm]
    exact Ideal.add_mem _ hQ' hx
  have h := Ideal.mem_map_of_mem g (ht n _ hmem)
  rw [Ideal.map_pow,map_sub,hQ,sub_zero,show g (w P) = P from RingHom.congr_fun hw P] at h
  exact pow_le_pow_left' hle n h

end MO364658.Tube

namespace MO364658.Tube
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {S I : Type} [CommRing S] [Algebra ℚ_[p] S]

def localized (B : Subring S) (hb : ∀ c, coeffs p S c ∈ B) : Subalgebra ℚ_[p] S where
  carrier := {x | ∃ n : ℕ, (p : S)^n * x ∈ B}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m,?_⟩
    rw [mul_add,pow_add,mul_assoc,mul_assoc]
    exact B.add_mem (by rw [mul_left_comm]; exact B.mul_mem (B.pow_mem (natCast_mem B _) _) hn)
      (B.mul_mem (B.pow_mem (natCast_mem B _) _) hm)
  mul_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨n+m,by rw [pow_add,mul_mul_mul_comm]; exact B.mul_mem hn hm⟩
  algebraMap_mem' := by
    intro c
    have := padic_isLocalizationAway p
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (p : ℤ_[p]) c
    refine ⟨n,?_⟩
    have h := hb a
    unfold coeffs at h
    rwa [RingHom.comp_apply,← ha,map_mul,map_pow,map_natCast,map_natCast,mul_comm] at h

theorem dense_generators [Algebra.FiniteType ℚ_[p] S] (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (t : I → S)
    (ha : ∀ x : S, approx (eval₂Hom (algebraMap ℚ_[p] S) t) (RingHom.ker ev ^ 2) x) :
    ∃ (s : Finset S) (z : s → S), (∀ j, z j ∈ RingHom.ker ev ^ 2) ∧
      DenseAt p (generated (coeffs p S) t z) := by
  classical
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType ℚ_[p] S).out
  let f := eval₂Hom (algebraMap ℚ_[p] S) t
  choose P hP using fun j : s => ha j.val
  let z := fun j : s => j.val - f (P j)
  let B := generated (coeffs p S) t z
  let L := localized (p := p) B mem_gen.1
  have hB : ∀ x ∈ B, x ∈ L := fun x hx => ⟨0,by simpa only [pow_zero,one_mul]⟩
  have hL : ∀ Q, f Q ∈ L := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [show f (C c) = _ from eval₂Hom_C _ _ _]; exact L.algebraMap_mem c
    | add a b ha hb => rw [map_add]; exact L.add_mem ha hb
    | mul_X a i h =>
      rw [map_mul,show f (X i) = _ from eval₂Hom_X' _ _ _]
      exact L.mul_mem h (hB _ (mem_gen.2.1 i))
  have he : Algebra.adjoin ℚ_[p] (↑s : Set S) ≤ L := by
    apply Algebra.adjoin_le
    intro x hx
    let j : s := ⟨x,hx⟩
    have h := L.add_mem (hB _ (mem_gen.2.2 j)) (hL (P j))
    change x - f (P j) + f (P j) ∈ L at h
    rwa [sub_add_cancel] at h
  rw [hs] at he
  exact ⟨s,z,hP,fun _ => he (Algebra.mem_top)⟩

end MO364658.Tube

namespace MO364658.Curve
open Module
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {R A : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}

theorem Value.add {x y : F} {a b : K} (h : Value ev x a) (h' : Value ev y b) :
    Value ev (x+y) (a+b) := by
  simpa using h.sub ((Value.zero _).sub h')

def ExactPole (ev : A →ₐ[K] K) (t : A) (x : F) (d : ℕ) : Prop :=
  ∃ c : K, c ≠ 0 ∧ Value ev (x*t.val^d) c

def OnePole (R : Subalgebra K F) (ev : A →ₐ[K] K) (t : A) : Prop :=
  ev t = 0 ∧ t ≠ 0 ∧ (∃ a b : R, b ≠ 0 ∧ t.val*b.val = a.val) ∧
  ∀ x : R, x ≠ 0 → ∃ d : ℕ, ExactPole ev t x.val d

namespace ExactPole
variable {x y : F} {d e : ℕ}

theorem mul (hx : ExactPole ev t x d) (hy : ExactPole ev t y e) :
    ExactPole ev t (x*y) (d+e) := by
  obtain ⟨c,hc,h⟩ := hx
  obtain ⟨b,hb,h'⟩ := hy
  exact ⟨c*b,mul_ne_zero hc hb,by rw [pow_add,mul_mul_mul_comm]; exact h.mul h'⟩

theorem pow (hx : ExactPole ev t x d) (n : ℕ) : ExactPole ev t (x^n) (n*d) := by
  obtain ⟨c,hc,h⟩ := hx
  refine ⟨c^n,pow_ne_zero _ hc,?_⟩
  rw [Nat.mul_comm n d,pow_mul,← mul_pow]; exact h.pow _

theorem up (hx : ExactPole ev t x d) (h : d ≤ e) :
    ∃ c, Value ev (x*t.val^e) c := by
  obtain ⟨c,_,hc⟩ := hx
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,← mul_assoc]
  exact ⟨_,hc.mul ((Value.regular ev t).pow m)⟩

theorem down (hx : ExactPole ev t x d) (ht : ev t = 0) {c : K} (h : Value ev (x*t.val^e) c) :
    d ≤ e ∧ (c = 0 ↔ d < e) := by
  obtain ⟨a,ha,he⟩ := hx
  rcases lt_trichotomy d e with hlt|heq|hlt
  · refine ⟨hlt.le,iff_of_true ?_ hlt⟩
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hm,Nat.add_assoc,pow_add,← mul_assoc] at h
    rw [h.unique (he.mul ((Value.regular ev t).pow _)),ht,zero_pow (by omega),mul_zero]
  · rw [heq] at he
    exact ⟨heq.le,iff_of_false ((h.unique he).symm ▸ ha) (not_lt_of_ge heq.ge)⟩
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hm,Nat.add_assoc,pow_add,← mul_assoc] at he
    exact (ha (by rw [he.unique (h.mul ((Value.regular ev t).pow _)),ht,
      zero_pow (by omega),mul_zero])).elim

theorem unique (hx : ExactPole ev t x d) (ht : ev t = 0) (hy : ExactPole ev t x e) : d = e := by
  obtain ⟨a,ha,h⟩ := hy
  obtain ⟨hle,he⟩ := hx.down ht h
  exact hle.antisymm (not_lt.mp (mt he.mpr ha))

theorem ne_zero (hx : ExactPole ev t x d) : x ≠ 0 := by
  obtain ⟨a,ha,h⟩ := hx
  intro he
  rw [he,zero_mul] at h
  exact ha (h.unique (Value.zero _))

end ExactPole
end MO364658.Curve

namespace MO364658.Curve.OnePole
open Module
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {R A : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}

def L (R : Subalgebra K F) (ev : A →ₐ[K] K) (t : A) (d : ℕ) : Submodule K R where
  carrier := {x | ∃ c, Value ev (x.val*t.val^d) c}
  zero_mem' := ⟨0,by rw [Subalgebra.coe_zero,zero_mul]; exact Value.zero ev⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_,by rw [Subalgebra.coe_add,add_mul]; exact ha.add hb⟩
  smul_mem' := by
    rintro c x ⟨a,ha⟩
    refine ⟨c*a,?_⟩
    change Value ev ((c • x.val)*_) _
    rw [smul_mul_assoc]
    exact ha.smul _

variable (H : OnePole R ev t)
include H

theorem cofinal : ∃ N : ℕ, ∀ d ≥ N, ∃ x : R, ExactPole ev t x.val d := by
  obtain ⟨a,b,hb,he⟩ := H.2.2.1
  have ht : t.val ≠ 0 := fun h => H.2.1 (Subtype.ext h)
  have hb' : b.val ≠ 0 := fun h => hb (Subtype.ext h)
  have ha : a ≠ 0 := fun h => mul_ne_zero ht hb' (by rw [he,h]; rfl)
  obtain ⟨n,hn⟩ := H.2.2.2 a ha
  have hm : ExactPole ev t b.val (n+1) := by
    obtain ⟨c,hc,h⟩ := hn
    exact ⟨c,hc,by rw [pow_succ',← mul_assoc,mul_comm b.val,he]; exact h⟩
  refine ⟨(n+1)*n,fun d hd => ?_⟩
  let q := d / (n+1)
  let r := d % (n+1)
  have hq : n ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hd)
  have hr : r ≤ n := Nat.le_of_lt_succ (Nat.mod_lt d (by omega))
  have hd' : d = (n+1)*q + r := (Nat.div_add_mod _ _).symm
  by_cases hr' : r = 0
  · rw [hr',add_zero,mul_comm] at hd'
    refine ⟨b^q,?_⟩
    rw [Subalgebra.coe_pow,hd']; exact hm.pow q
  have heq : d = (n+1-r)*n + (q+1-(n+1-r))*(n+1) := by
    have he1 : n+1-r ≤ q+1 := by omega
    rw [Nat.sub_mul _ _ (n+1),← Nat.add_sub_assoc (Nat.mul_le_mul_right _ he1)]
    apply Nat.eq_sub_of_add_eq
    calc d + (n+1-r)*(n+1) = (n+1)*q+r+(n+1-r)*(n+1) := by rw [← hd']
         _ = (n+1-r)*n + (q+1)*(n+1) := by
            rw [Nat.mul_add (n+1-r),Nat.mul_one,Nat.add_mul q 1,one_mul,
              Nat.mul_comm (n+1) q]
            omega
  refine ⟨a^(n+1-r)*b^(q+1-(n+1-r)),?_⟩
  rw [Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_pow,heq]
  exact (hn.pow _).mul (hm.pow _)

theorem mem_iff {x : R} {d : ℕ} (h : ExactPole ev t x.val d) (n : ℕ) :
    x ∈ L R ev t n ↔ d ≤ n := by
  constructor
  · rintro ⟨_,hc⟩; exact (h.down H.1 hc).1
  · exact h.up

theorem mono : Monotone (L R ev t) := by
  intro m n hmn x hx
  by_cases h : x = 0
  · rw [h]; exact Submodule.zero_mem _
  obtain ⟨d,hd⟩ := H.2.2.2 x h
  exact (H.mem_iff hd _).mpr (((H.mem_iff hd _).mp hx).trans hmn)

theorem smaller {x : R} {n : ℕ} (h : Value ev (x.val*t.val^(n+1)) 0) :
    x ∈ L R ev t n := by
  by_cases hx : x = 0
  · rw [hx]; exact Submodule.zero_mem _
  obtain ⟨d,hd⟩ := H.2.2.2 x hx
  exact (H.mem_iff hd _).mpr (Nat.le_of_lt_succ ((hd.down H.1 h).2.mp rfl))

theorem decompose {x y : R} {n : ℕ} (hx : x ∈ L R ev t (n+1))
    (hy : ExactPole ev t y.val (n+1)) :
    ∃ c : K, x - c • y ∈ L R ev t n := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb,he⟩ := hy
  refine ⟨a/b,H.smaller ?_⟩
  change Value ev ((x.val - (a/b) • y.val) * _) _
  rw [sub_mul,smul_mul_assoc]
  simpa only [div_mul_cancel₀ _ hb,sub_self] using ha.sub (he.smul (a/b))

end MO364658.Curve.OnePole

namespace MO364658.Curve.OnePole
open Module
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {R A : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}
    (H : OnePole R ev t)
include H

theorem zero_le_span : L R ev t 0 ≤ K ∙ (1 : R) := by
  intro x hx
  obtain ⟨c,hc⟩ := hx
  rw [pow_zero,mul_one] at hc
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  by_contra he
  obtain ⟨d,hd⟩ := H.2.2.2 _ (sub_ne_zero.mpr (Ne.symm he))
  have he' : Value ev ((x - c • (1:R)).val * t.val^0) 0 := by
    rw [pow_zero,mul_one]
    change Value ev (x.val - c • (1 : F)) 0
    rw [Algebra.smul_def,mul_one]
    simpa using hc.sub (Value.const ev c)
  exact Nat.not_lt_zero _ ((hd.down H.1 he').2.mp rfl)

theorem step (n : ℕ) : ∃ y : R, L R ev t (n+1) = L R ev t n ⊔ K ∙ y := by
  by_cases h : ∃ y : R, ExactPole ev t y.val (n+1)
  · obtain ⟨y,hy⟩ := h
    refine ⟨y,le_antisymm ?_ (sup_le (H.mono (Nat.le_succ _)) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((H.mem_iff hy _).mpr le_rfl)))⟩
    intro x hx
    obtain ⟨c,hc⟩ := H.decompose hx hy
    exact Submodule.mem_sup.mpr ⟨_,hc,c • y,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,sub_add_cancel _ _⟩
  refine ⟨0,?_⟩
  rw [Submodule.span_zero_singleton,sup_bot_eq]
  refine le_antisymm (fun x hx => ?_) (H.mono (Nat.le_succ _))
  by_cases hx0 : x = 0
  · rw [hx0]; exact Submodule.zero_mem _
  obtain ⟨d,hd⟩ := H.2.2.2 x hx0
  have hle := (H.mem_iff hd _).mp hx
  have hne : d ≠ n+1 := fun he => h ⟨x,he ▸ hd⟩
  exact (H.mem_iff hd _).mpr (by omega)

theorem finite (n : ℕ) : FiniteDimensional K (L R ev t n) := by
  induction n with
  | zero => exact Submodule.finiteDimensional_of_le H.zero_le_span
  | succ n ih =>
    obtain ⟨y,h⟩ := H.step n
    rw [h]; infer_instance

theorem dim_le_succ (n : ℕ) :
    finrank K (L R ev t (n+1)) ≤ finrank K (L R ev t n) + 1 := by
  obtain ⟨y,h⟩ := H.step n
  have := H.finite n
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (L R ev t n) (K ∙ y)
  have hh : finrank K (K ∙ y) ≤ 1 := finrank_span_le_card {y}
  rw [h]
  omega

theorem dim_le (n : ℕ) : finrank K (L R ev t n) ≤ n+1 := by
  induction n with
  | zero => exact (Submodule.finrank_mono H.zero_le_span).trans (finrank_span_le_card {(1:R)})
  | succ n ih => exact (H.dim_le_succ n).trans (Nat.succ_le_succ ih)

theorem formula {N : ℕ} (hN : ∀ d ≥ N, ∃ x : R, ExactPole ev t x.val d)
    (n : ℕ) (hn : N ≤ n) :
    finrank K (L R ev t n) + (N + 1 - finrank K (L R ev t N)) = n+1 := by
  induction n,hn using Nat.le_induction with
  | base => exact Nat.add_sub_of_le (H.dim_le N)
  | succ n hn ih =>
    obtain ⟨y,hy⟩ := hN (n+1) (by omega)
    have hlt : L R ev t n < L R ev t (n+1) := by
      refine lt_of_le_of_ne (H.mono (Nat.le_succ _)) ?_
      intro he
      have h := (H.mem_iff hy n).mp (he ▸ (show y ∈ L R ev t (n+1) from (H.mem_iff hy _).mpr le_rfl))
      omega
    have := H.finite (n+1)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := H.dim_le_succ n
    omega

end MO364658.Curve.OnePole

namespace MO364658.Curve.OnePole
open Module
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {R A : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}
    (H : OnePole R ev t)
include H

theorem approximate {N : ℕ} (hN : ∀ d ≥ N, ∃ x : R, ExactPole ev t x.val d)
    {x : R} {d : ℕ} (hx : ExactPole ev t x.val d) {I : Ideal R} (hI : x ∈ I) :
    Function.Surjective (((Ideal.Quotient.mkₐ K I).toLinearMap).domRestrict (L R ev t (N+d))) := by
  have ha : ∀ n, ∀ z ∈ L R ev t n, ∃ w ∈ L R ev t (N+d), z-w ∈ I := by
    intro n
    induction n with
    | zero =>
      intro z hz
      exact ⟨z,H.mono (Nat.zero_le _) hz,by rw [sub_self]; exact I.zero_mem⟩
    | succ n ih =>
      intro z hz
      by_cases hn : n+1 ≤ N+d
      · exact ⟨z,H.mono hn hz,by rw [sub_self]; exact I.zero_mem⟩
      obtain ⟨b,hb⟩ := hN (n+1-d) (by omega)
      have he : ExactPole ev t (x*b).val (n+1) := by
        have h := hx.mul hb
        rwa [Nat.add_sub_of_le (by omega : d ≤ n+1)] at h
      obtain ⟨c,hc⟩ := H.decompose hz he
      obtain ⟨w,hw,hw'⟩ := ih _ hc
      refine ⟨w,hw,?_⟩
      have h1 : c • (x*b) ∈ I := (I.restrictScalars K).smul_mem _ (I.mul_mem_right b hI)
      rw [sub_right_comm] at hw'
      simpa only [sub_add_cancel] using I.add_mem hw' h1
  intro w
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
  by_cases hz : z = 0
  · rw [hz,map_zero]; exact ⟨0,map_zero _⟩
  obtain ⟨n,hn⟩ := H.2.2.2 z hz
  obtain ⟨y,hy,he⟩ := ha n z ((H.mem_iff hn _).mpr le_rfl)
  exact ⟨⟨y,hy⟩,(Ideal.Quotient.eq.mpr he).symm⟩

theorem finite_quot (I : Ideal R) (hi : I ≠ 0) : FiniteDimensional K (R ⧸ I) := by
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show I ≠ ⊥ from hi)
  obtain ⟨d,hd⟩ := H.2.2.2 x hx'
  obtain ⟨N,hN⟩ := H.cofinal
  have := H.finite (N+d)
  exact Module.Finite.of_surjective _ (H.approximate hN hd hx)

theorem intersection {x : R} {d : ℕ} (hx : ExactPole ev t x.val d) (N : ℕ) :
    L R ev t (N+d) ⊓ (Ideal.span {x}).restrictScalars K =
      (L R ev t N).map (LinearMap.mul K R x) := by
  ext y
  constructor
  · rintro ⟨hy,h⟩
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp (show y ∈ Ideal.span {x} from h)
    refine ⟨z,?_,rfl⟩
    by_cases hz : z = 0
    · rw [hz]; exact Submodule.zero_mem _
    obtain ⟨m,hm⟩ := H.2.2.2 z hz
    have h := (H.mem_iff (x := x*z) (hx.mul hm) _).mp hy
    exact (H.mem_iff hm _).mpr (by omega)
  · rintro ⟨z,hz,rfl⟩
    refine ⟨?_,Ideal.mem_span_singleton.mpr ⟨z,rfl⟩⟩
    by_cases hz' : z = 0
    · rw [hz',map_zero]; exact Submodule.zero_mem _
    obtain ⟨m,hm⟩ := H.2.2.2 z hz'
    have h := (H.mem_iff hm _).mp hz
    exact (H.mem_iff (x := x*z) (hx.mul hm) _).mpr (by omega)

theorem colength {x : R} {d : ℕ} (hx : ExactPole ev t x.val d) :
    pole K x = d := by
  obtain ⟨N,hN⟩ := H.cofinal
  have := H.finite (N+d)
  have := H.finite N
  have hi : Function.Injective (LinearMap.mul K R x) := fun _ _ h =>
    mul_left_cancel₀ (show x ≠ 0 from fun he => hx.ne_zero (by rw [he]; rfl)) h
  have hh := quotient_rank (L R ev t (N+d)) (Ideal.span {x})
  rw [LinearMap.range_eq_top.mpr (H.approximate hN hx (Ideal.mem_span_singleton_self x)),finrank_top,
    H.intersection hx,← (Submodule.equivMapOfInjective _ hi _).finrank_eq] at hh
  have h1 := H.formula hN (N+d) (by omega)
  have h2 := H.formula hN N le_rfl
  unfold pole
  omega

theorem poles : PoleAt R ev t ∧ Nonempty (Poles K R) := by
  have hp : PoleAt R ev t := by
    refine ⟨H.1,fun x hx => ?_⟩
    obtain ⟨d,hd⟩ := H.2.2.2 x hx
    rw [H.colength hd]
    exact hd
  obtain ⟨N,hN⟩ := H.cofinal
  refine ⟨hp,⟨⟨N+1-finrank K (L R ev t N),N,L R ev t,H.finite,?_,H.formula hN,H.finite_quot⟩⟩⟩
  intro x hx n
  obtain ⟨d,hd⟩ := H.2.2.2 x hx
  rw [H.colength hd]
  exact H.mem_iff hd n

end MO364658.Curve.OnePole

namespace MO364658.Curve
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R A : Subalgebra K F}

def den (R : Subalgebra K F) (x : F) : Ideal R where
  carrier := {r | r.val*x ∈ R}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (a+b).val*x ∈ R
    rw [Subalgebra.coe_add,add_mul]; exact R.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change (a*b).val*x ∈ R
    rw [Subalgebra.coe_mul,mul_assoc]; exact R.mul_mem a.2 hb

theorem den_mem {x : F} : den R x = ⊤ ↔ x ∈ R := by
  rw [Ideal.eq_top_iff_one]
  change (1:R).val*x ∈ R ↔ _
  rw [Subalgebra.coe_one,one_mul]

def awayRing (a : R) : Subalgebra R F where
  carrier := {x | ∃ n : ℕ, a.val^n * x ∈ R}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m,?_⟩
    rw [mul_add,pow_add,mul_assoc,mul_assoc]
    exact R.add_mem (by rw [mul_left_comm]; exact R.mul_mem (R.pow_mem a.2 _) hn)
      (R.mul_mem (R.pow_mem a.2 _) hm)
  mul_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨n+m,by rw [pow_add,mul_mul_mul_comm]; exact R.mul_mem hn hm⟩
  algebraMap_mem' := fun x => ⟨0,by rw [pow_zero,one_mul]; exact x.2⟩

theorem away_localization {a : R} (ha : a ≠ 0) : IsLocalization.Away a (awayRing a) := by
  have hn : a.val ≠ 0 := fun h => ha (Subtype.ext h)
  apply IsLocalization.Away.mk
  · let b : awayRing a := ⟨a.val⁻¹,1,by rw [pow_one,mul_inv_cancel₀ hn]; exact R.one_mem⟩
    exact IsUnit.of_mul_eq_one b (Subtype.ext (mul_inv_cancel₀ hn))
  · intro x
    obtain ⟨n,hn⟩ := x.property
    exact ⟨n,⟨_,hn⟩,Subtype.ext (by
      rw [Subalgebra.coe_mul,Subalgebra.coe_pow]; exact mul_comm _ _)⟩
  · intro x y h
    have h' : x = y := Subtype.ext (congrArg (awayRing a).val h)
    exact ⟨0,by rw [h']⟩

def outside (R : Subalgebra K F) (I : Ideal R) : Subalgebra K F :=
  ⨅ a : I, (awayRing a.val).restrictScalars K

theorem mem_outside {I : Ideal R} {x : F} :
    x ∈ outside R I ↔ I ≤ (den R x).radical := by
  rw [outside,Algebra.mem_iInf]
  constructor
  · intro h a ha
    obtain ⟨n,hn⟩ := h ⟨a,ha⟩
    exact ⟨n,by change (a^n).val*x ∈ R; rwa [Subalgebra.coe_pow]⟩
  · intro h a
    obtain ⟨n,hn⟩ := h a.2
    exact ⟨n,by rwa [← Subalgebra.coe_pow]⟩

theorem mem_outside_pow [IsNoetherianRing R] {I : Ideal R} {x : F} :
    x ∈ outside R I ↔ ∃ n : ℕ, I^n ≤ den R x := by
  rw [mem_outside]
  exact ⟨fun h => Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian I),
    fun ⟨n,hn⟩ a ha => ⟨n,hn (Ideal.pow_mem_pow ha n)⟩⟩

theorem base_outside (I : Ideal R) : R ≤ outside R I := by
  intro x hx
  rw [mem_outside,den_mem.mpr hx,Ideal.radical_top]
  exact le_top

theorem away_integral {a : R} [IsIntegrallyClosed R] [IsFractionRing R F]
    {x : F} (hx : IsIntegral (awayRing a) x) : x ∈ awayRing a := by
  by_cases ha : a = 0
  · exact ⟨1,by rw [ha,Subalgebra.coe_zero,pow_one,zero_mul]; exact R.zero_mem⟩
  have h := away_localization ha
  obtain ⟨⟨b,hb⟩,he⟩ := hx.exists_multiple_integral_of_isLocalization (Submonoid.powers a) _
  obtain ⟨n,rfl⟩ := hb
  obtain ⟨c,hc⟩ := (isIntegrallyClosed_iff F).mp ‹IsIntegrallyClosed R› he
  refine ⟨n,?_⟩
  rw [← Subalgebra.coe_pow,show (a^n).val*x = c.val from hc.symm]
  exact c.2

theorem integral_outside [IsIntegrallyClosed R] [IsFractionRing R F] {I : Ideal R}
    {x : F} (hx : IsIntegral (outside R I) x) : x ∈ outside R I := by
  rw [outside,Algebra.mem_iInf]
  intro a
  apply away_integral (a := a.val)
  let i := Subalgebra.inclusion (show outside R I ≤ (awayRing a.val).restrictScalars K from
    iInf_le _ a)
  exact RingHom.IsIntegralElem.of_comp (f := i.toRingHom) (g := algebraMap (awayRing a.val) F) hx

end MO364658.Curve

namespace MO364658.Curve
open Module
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R A : Subalgebra K F}

theorem affine_quotient (K : Type) [Field K] {S : Type} [CommRing S]
    [IsDedekindDomain S] [Algebra K S] [Algebra.FiniteType K S] (I : Ideal S) (hi : I ≠ 0) :
    FiniteDimensional K (S ⧸ I) := by
  apply (Module.finite_iff_krullDimLE_zero _ _).mpr
  apply Ring.krullDimLE_zero_iff.mpr
  intro J hJ
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := S)
  apply (hJ.comap (Ideal.Quotient.mk I)).isMaximal
  intro he
  apply hi
  exact le_bot_iff.mp (show I ≤ ⊥ from he ▸
    (show I ≤ Ideal.comap (Ideal.Quotient.mk I) J from
      fun x hx => show Ideal.Quotient.mk I x ∈ J from
        (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ J.zero_mem))

theorem OnePole.noeth {ev : A →ₐ[K] K} {t : A} (H : OnePole R ev t) :
    IsNoetherianRing R := by
  refine (isNoetherianRing_iff_ideal_fg R).mpr fun I => ?_
  by_cases hI : I = 0
  · exact hI ▸ Submodule.fg_bot
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (Submodule.mkQ (Ideal.span {x})) ?_ ?_
  · have := H.finite_quot (Ideal.span {x}) (by simpa using hx')
    have : IsNoetherian R (R ⧸ Ideal.span {x}) := isNoetherian_of_tower K inferInstance
    exact IsNoetherian.noetherian _
  · rw [Submodule.ker_mkQ,inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hx)]
    exact Submodule.fg_span_singleton x

theorem OnePole.dedekind {ev : A →ₐ[K] K} {t : A} (H : OnePole R ev t)
    (hint : ∀ x : F, IsIntegral R x → x ∈ R) [IsFractionRing R F] :
    IsDedekindDomain R := by
  apply (isDedekindDomain_iff R F).mpr
  refine ⟨inferInstance,H.noeth,⟨?_⟩,fun {x} hx => ⟨⟨_,hint x hx⟩,rfl⟩⟩
  intro I hi h
  have := H.finite_quot I hi
  exact Ideal.Quotient.maximal_of_isField I (isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K))

end MO364658.Curve

namespace MO364658.Curve
open Module Filter
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A H : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}

def window (H : Subalgebra K F) (t : A) (n : ℕ) : Submodule K A where
  carrier := {x | t.val⁻¹^n * x.val ∈ H}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change t.val⁻¹^n * (x+y).val ∈ H
    rw [Subalgebra.coe_add,mul_add]; exact H.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change t.val⁻¹^n * (c • x.val) ∈ H
    rw [mul_smul_comm]
    exact H.toSubmodule.smul_mem c hx

structure Charts (H : Subalgebra K F) (ev : A →ₐ[K] K) (t : A) : Prop where
  atZero : ev t = 0
  simple : t ∉ RingHom.ker ev ^ 2
  inv_mem : t.val⁻¹ ∈ H
  exhaust : ∀ x : A, ∃ n, x ∈ window H t n
  constant : ∀ x : A, x.val ∈ H → ev x = 0 → x = 0
  integral : ∀ x : A, IsIntegral (Algebra.adjoin K {t.val}) x.val

namespace Charts
variable (C : Charts H ev t)
include C

theorem ne : t ≠ 0 := fun h => C.simple (by rw [h]; exact Ideal.zero_mem _)
theorem nz : t.val ≠ 0 := fun h => C.ne (Subtype.ext h)

theorem increases : Monotone (window H t) := by
  intro a b hab x hx
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
  change t.val⁻¹^(a+c) * x.val ∈ H
  rw [Nat.add_comm,pow_add,mul_assoc]
  exact H.mul_mem (H.pow_mem C.inv_mem _) hx

theorem shift {x : A} {n : ℕ} (hx : x ∈ window H t n) :
    t*x ∈ window H t (n+1) := by
  change t.val⁻¹^(n+1)*(t*x).val ∈ H
  rw [Subalgebra.coe_mul,pow_succ,mul_assoc,inv_mul_cancel_left₀ C.nz]
  exact hx

theorem eventually_mem (x : A) : ∀ᶠ n : ℕ in atTop, x ∈ window H t n := by
  obtain ⟨a,ha⟩ := C.exhaust x
  filter_upwards [eventually_ge_atTop a] with n hn using C.increases hn ha

variable [IsDedekindDomain A] [Algebra.FiniteType K A]

theorem onto_mod : ∃ q : ℕ, ∀ x : A, ∃ y ∈ window H t q, x-y ∈ Ideal.span {t} := by
  let I := Ideal.span {t}
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap
  have h := affine_quotient K I (by simpa [I] using C.ne)
  obtain ⟨s,hs⟩ := h.fg_top
  choose a ha using fun x : s => Ideal.Quotient.mk_surjective x.val
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun i => C.eventually_mem (a i)).exists
  have htop : (⊤ : Submodule K (A ⧸ I)) ≤ (window H t n).map f := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    intro b hb
    exact ⟨_,hn ⟨b,hb⟩,ha _⟩
  refine ⟨n,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := htop (show f x ∈ (⊤ : Submodule K (A ⧸ I)) from trivial)
  exact ⟨y,hy,Ideal.Quotient.eq.mp he.symm⟩

theorem onto_powers : ∃ q : ℕ, ∀ n : ℕ,
    Function.Surjective (((Ideal.Quotient.mkₐ K (Ideal.span {t}^n)).toLinearMap).domRestrict
      (window H t (q+n))) := by
  obtain ⟨q,hq⟩ := C.onto_mod
  have hs : ∀ (n : ℕ) (x : A), ∃ y ∈ window H t (q+n), x-y ∈ Ideal.span {t}^n := by
    intro n
    induction n with
    | zero =>
      exact fun x => ⟨0,Submodule.zero_mem _,by rw [pow_zero,Ideal.one_eq_top]; trivial⟩
    | succ n ih =>
      intro x
      obtain ⟨y,hy,h⟩ := hq x
      obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp h
      obtain ⟨b,hb,he⟩ := ih z
      refine ⟨y+t*b,Submodule.add_mem _ (C.increases (by omega) hy) ?_,?_⟩
      · rw [← Nat.add_assoc]; exact C.shift hb
      · rw [← sub_sub,hz,← mul_sub,pow_succ']
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) he
  refine ⟨q,fun n y => ?_⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z,hz,he⟩ := hs n x
  exact ⟨⟨z,hz⟩,(Ideal.Quotient.eq.mpr he).symm⟩
end Charts
end MO364658.Curve

namespace MO364658.Curve
open Module
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A H : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}

theorem ev_surj (ev : A →ₐ[K] K) : Function.Surjective ev :=
  fun x => ⟨algebraMap K A x,ev.commutes x⟩

theorem ev_quot (ev : A →ₐ[K] K) : finrank K (A ⧸ RingHom.ker ev) = 1 :=
  (Ideal.quotientKerAlgEquivOfSurjective (ev_surj ev)).toLinearEquiv.finrank_eq.trans
    (finrank_self _)

namespace Charts
variable [IsDedekindDomain A] (C : Charts H ev t)
include C

theorem split :
    ∃ J : Ideal A, J ≠ 0 ∧ RingHom.ker ev * J = Ideal.span {t} ∧
      RingHom.ker ev ⊔ J = ⊤ := by
  let M := RingHom.ker ev
  have ht : t ∈ M := C.atZero
  obtain ⟨J,he⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem M).mpr ht)
  have hj : J ≠ 0 := fun h => C.ne (Ideal.span_singleton_eq_bot.mp
    (he.trans (by rw [h,mul_zero]; rfl)))
  have hm : M.IsMaximal := RingHom.ker_isMaximal_of_surjective ev (ev_surj ev)
  refine ⟨J,hj,he.symm,hm.1.2 _ (lt_of_le_of_ne le_sup_left ?_)⟩
  intro h
  have hle : J ≤ M := h.symm ▸ (show J ≤ M ⊔ J from le_sup_right)
  apply C.simple
  rw [sq]
  exact (show M * J ≤ M * M from Ideal.mul_mono le_rfl hle) (he ▸ Ideal.mem_span_singleton_self t)

omit [IsDedekindDomain A] in
theorem ker_ne : RingHom.ker ev ≠ 0 := by
  intro h
  have he : t ∈ RingHom.ker ev := C.atZero
  rw [h] at he
  exact C.ne he

variable [Algebra.FiniteType K A]

theorem many_sections {J : Ideal A} (hj : J ≠ 0)
    (he : RingHom.ker ev * J = Ideal.span {t}) (d : ℕ) :
    ∃ (n : ℕ) (x : A), x ≠ 0 ∧ x ∈ J^n ∧
      ∃ k : ℕ, n = k+d ∧ x ∈ window H t k := by
  obtain ⟨q,hq⟩ := C.onto_powers
  let j := finrank K (A ⧸ J)
  let m := (q+d)*j+1
  let n := q+m+d
  let W := window H t (q+m)
  let f := (Ideal.Quotient.mkₐ K (J^n)).toLinearMap.domRestrict W
  have : FiniteDimensional K (A ⧸ J^n) := affine_quotient K _ (pow_ne_zero _ hj)
  have hn : ¬Function.Injective f := by
    intro hf
    have : FiniteDimensional K W := Module.Finite.of_injective f hf
    have h1 := LinearMap.finrank_le_finrank_of_surjective (hq m)
    have h2 := LinearMap.finrank_le_finrank_of_injective hf
    have h3 := h1.trans h2
    have hpow : ∀ (I : Ideal A), I ≠ 0 → ∀ l : ℕ,
        finrank K (A ⧸ I ^ l) = l * finrank K (A ⧸ I) := by
      intro I hi l
      induction l with
      | zero =>
        rw [pow_zero,zero_mul,Ideal.one_eq_top]
        exact Module.finrank_zero_of_subsingleton
      | succ l ih =>
        rw [pow_succ,quotient_mul K (affine_quotient K) (pow_ne_zero _ hi) hi,ih,Nat.succ_mul]
    rw [hpow _ (by simpa using C.ne),hpow J hj,← he,
      quotient_mul K (affine_quotient K) C.ker_ne hj,ev_quot] at h3
    change m * (1+j) ≤ (q+m+d)*j at h3
    rw [mul_add,mul_one,add_right_comm q m d,add_mul (q+d) m j] at h3
    unfold m at *
    omega
  have hker : LinearMap.ker f ≠ ⊥ := mt LinearMap.ker_eq_bot.mp hn
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨n,x.val,fun h => hx' (Subtype.ext h),Ideal.Quotient.eq_zero_iff_mem.mp hx,
    q+m,rfl,x.2⟩

end Charts
end MO364658.Curve

namespace MO364658.Curve
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A H : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}

def punctured (H : Subalgebra K F) (ev : A →ₐ[K] K) :=
  outside A (RingHom.ker ev) ⊓ H

theorem regular_point [IsNoetherianRing A] {x : F} (hx : x ∈ outside A (RingHom.ker ev))
    {c : K} (h : Value ev x c) : x ∈ A := by
  obtain ⟨n,hn⟩ := mem_outside_pow.mp hx
  obtain ⟨a,b,hb,he,_⟩ := h
  have hm := RingHom.ker_isMaximal_of_surjective ev (ev_surj ev)
  have hu : RingHom.ker ev ⊔ Ideal.span {b} = ⊤ :=
    hm.1.2 _ (Submodule.lt_sup_iff_notMem.mpr hb)
  have hle : Ideal.span {b} ≤ den A x := (Ideal.span_singleton_le_iff_mem _).mpr (by
    change b.val * x ∈ A
    rw [mul_comm,he]; exact a.2)
  exact den_mem.mp (top_unique (by
    rw [← Ideal.pow_sup_eq_top (n := n) hu]
    exact sup_le hn hle))

namespace Charts
variable [IsDedekindDomain A] (C : Charts H ev t)
include C

theorem clear_zero {x : F} (hx : x ∈ outside A (RingHom.ker ev))
    (a : A) (he : t.val * x = a.val) (ha : ev a = 0) : x ∈ A := by
  obtain ⟨J,_,hj,hu⟩ := C.split
  have hle : J ≤ den A x := by
    intro b hb
    have h : a*b ∈ RingHom.ker ev * J := Ideal.mul_mem_mul ha hb
    rw [hj,Ideal.mem_span_singleton] at h
    obtain ⟨c,hc⟩ := h
    have e : b.val * x = c.val := by
      apply mul_left_cancel₀ C.nz
      rw [mul_comm b.val,← mul_assoc,he,← Subalgebra.coe_mul,hc,Subalgebra.coe_mul]
    change b.val*x ∈ A
    rw [e]; exact c.2
  obtain ⟨n,hn⟩ := mem_outside_pow.mp hx
  exact den_mem.mp (top_unique (by
    rw [← Ideal.pow_sup_eq_top (n := n) hu]
    exact sup_le hn hle))

theorem pole_exists {x : F} (hx : x ∈ punctured H ev) (hx' : x ≠ 0) :
    ∃ n, ExactPole ev t x n := by
  have hh : x ∈ awayRing t := (Algebra.mem_iInf.mp hx.1) ⟨t,C.atZero⟩
  obtain ⟨n,hn⟩ := hh
  have he : ∀ n : ℕ, t.val^n*x ∈ A → ∃ d, ExactPole ev t x d := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero,one_mul]
      intro h
      let y : A := ⟨x,h⟩
      have hn' : ev y ≠ 0 := fun h0 => hx' (congrArg A.val (C.constant y hx.2 h0))
      exact ⟨0,ev y,hn',by rw [pow_zero,mul_one]; exact Value.regular ev y⟩
    | succ m ih =>
      intro h
      let a : A := ⟨_,h⟩
      by_cases ha : ev a = 0
      · apply ih
        apply C.clear_zero (a := a) _ _ ha
        · exact (outside A _).mul_mem (base_outside _ (A.pow_mem t.2 _)) hx.1
        · change _ = t.val^(m+1)*x
          rw [pow_succ',mul_assoc]
      exact ⟨m+1,ev a,ha,by rw [mul_comm]; exact Value.regular ev a⟩
  exact he n hn

variable [Algebra.FiniteType K A]

theorem vanish (d : ℕ) :
    ∃ b : punctured H ev, b ≠ 0 ∧ b.val * t.val^d ∈ H := by
  obtain ⟨J,hj,he,_⟩ := C.split
  obtain ⟨n,x,hx,hx',k,rfl,hk⟩ := C.many_sections hj he d
  let b := t.val⁻¹^(k+d)*x.val
  have hb : b * t.val^d ∈ H := by
    have hw : b*t.val^d = t.val⁻¹^k*x.val := by
      unfold b
      rw [pow_add]
      calc _ = (t.val⁻¹^d * t.val^d) * (t.val⁻¹^k * x.val) := by ring
           _ = _ := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero d C.nz),one_mul]
    rw [hw]; exact hk
  have h1 : b ∈ H := by
    change t.val⁻¹^(k+d)*x.val ∈ H
    rw [Nat.add_comm k d,pow_add,mul_assoc]
    exact H.mul_mem (H.pow_mem C.inv_mem _) hk
  have h2 : b ∈ outside A (RingHom.ker ev) := by
    apply mem_outside_pow.mpr
    refine ⟨k+d,fun y hy => ?_⟩
    have hh := Ideal.mul_mem_mul hy hx'
    rw [← mul_pow,he,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hh
    obtain ⟨u,hu⟩ := hh
    change y.val * (t.val⁻¹^(k+d)*x.val) ∈ A
    rw [mul_left_comm,← Subalgebra.coe_mul,hu,Subalgebra.coe_mul,Subalgebra.coe_pow,
      inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ C.nz)]
    exact u.2
  exact ⟨⟨b,h2,h1⟩,fun h => (mul_ne_zero (pow_ne_zero _ (inv_ne_zero C.nz))
    (show x.val ≠ 0 from fun e => hx (Subtype.ext e))) (congrArg Subtype.val h),hb⟩

end Charts
end MO364658.Curve

namespace MO364658.Curve
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A H R : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}

theorem frac (A : Subalgebra K F) [IsFractionRing A F] (x : F) :
    ∃ a b : A, b ≠ 0 ∧ x * b.val = a.val := by
  obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective A x
  have hb' := mem_nonZeroDivisors_iff_ne_zero.mp hb
  exact ⟨a,b,hb',(eq_div_iff (show b.val ≠ 0 from fun h => hb' (Subtype.ext h))).mp hx.symm⟩

theorem fractions_from [IsFractionRing A F]
    (hf : ∀ x : A, ∃ b : R, b ≠ 0 ∧ b.val*x.val ∈ R) : IsFractionRing R F := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,_,hx⟩ := IsFractionRing.div_surjective A x
  obtain ⟨u,hu,ha⟩ := hf a
  obtain ⟨v,hv,hb⟩ := hf b
  refine ⟨⟨_,R.mul_mem v.2 ha⟩,⟨_,R.mul_mem u.2 hb⟩,?_⟩
  have hu' : u.val ≠ 0 := fun h => hu (Subtype.ext h)
  have hv' : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  change x = v.val*(u.val*a.val)/(u.val*(v.val*b.val))
  rw [← mul_assoc,← mul_assoc,mul_comm v.val,
    mul_div_mul_left _ _ (mul_ne_zero hu' hv')]
  exact hx.symm

theorem normal_of_subalgebra [IsIntegrallyClosed A] [IsFractionRing A F]
    (h : R ≤ A) {x : F} (hx : IsIntegral R x) : x ∈ A := by
  have he : IsIntegral A x :=
    RingHom.IsIntegralElem.of_comp (f := (Subalgebra.inclusion h).toRingHom)
      (g := algebraMap A F) hx
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff F).mp ‹IsIntegrallyClosed A› he
  exact ha ▸ a.2

namespace Charts
variable [IsDedekindDomain A] [Algebra.FiniteType K A] (C : Charts H ev t)
include C

theorem fraction (x : A) :
    ∃ b : punctured H ev, b ≠ 0 ∧ b.val*x.val ∈ punctured H ev := by
  obtain ⟨n,hn⟩ := C.exhaust x
  obtain ⟨b,hb,h⟩ := C.vanish n
  refine ⟨b,hb,(outside A _).mul_mem b.2.1 (base_outside _ x.2),?_⟩
  have h' : t.val⁻¹^n*x.val ∈ H := hn
  have he := H.mul_mem h h'
  rwa [inv_pow,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ C.nz)] at he

theorem one_pole : OnePole (punctured H ev) ev t := by
  obtain ⟨b,hb,h⟩ := C.fraction t
  refine ⟨C.atZero,C.ne,⟨⟨_,h⟩,b,hb,mul_comm _ _⟩,?_⟩
  intro x hx
  exact C.pole_exists x.2 (fun h => hx (Subtype.ext h))

variable [IsFractionRing A F]

omit [Algebra.FiniteType K A] [IsDedekindDomain A] in
theorem fraction_inf : IsFractionRing H F := by
  apply fractions_from (A := A)
  intro x
  obtain ⟨n,hn⟩ := C.exhaust x
  exact ⟨⟨_,H.pow_mem C.inv_mem n⟩,fun h => pow_ne_zero n (inv_ne_zero C.nz)
    (congrArg Subtype.val h),hn⟩

theorem domain [IsIntegrallyClosed H] : IsDedekindDomain (punctured H ev) := by
  have := C.fraction_inf
  have := fractions_from C.fraction
  apply C.one_pole.dedekind
  intro x hx
  refine ⟨integral_outside ?_,normal_of_subalgebra (R := punctured H ev) inf_le_right hx⟩
  let i := Subalgebra.inclusion (show punctured H ev ≤ outside A (RingHom.ker ev) from inf_le_left)
  exact RingHom.IsIntegralElem.of_comp (f := i.toRingHom) (g := algebraMap (outside A (RingHom.ker ev)) F) hx

end Charts
end MO364658.Curve

namespace MO364658.Curve
open Module
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A H R : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}

theorem Value.div {x y : F} {a b : K} (hx : Value ev x a) (hy : Value ev y b) (hb : b ≠ 0) :
    Value ev (y⁻¹*x) (b⁻¹*a) := by
  apply Value.mul _ hx
  obtain ⟨c,d,hd,he,h⟩ := hy
  have hn : y ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at he
    have hc : c = 0 := Subtype.ext he.symm
    exact mul_ne_zero hb hd (by rw [← h,hc,map_zero])
  exact ⟨d,c,by rw [h]; exact mul_ne_zero hb hd,by rw [← he,inv_mul_cancel_left₀ hn],
    by rw [h,inv_mul_cancel_left₀ hb]⟩

theorem power_mem (R S : Subalgebra K F) {J : Ideal R} {c : F}
    (h : ∀ y ∈ J, c * y.val ∈ S) (hs : R ≤ S) (n : ℕ) :
    ∀ y ∈ J ^ n, c ^ n * y.val ∈ S := by
  induction n with
  | zero =>
    intro y _
    rw [pow_zero,one_mul]; exact hs y.2
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [Subalgebra.coe_mul,pow_succ,mul_mul_mul_comm]
      exact S.mul_mem (ih a ha) (h b hb)
    · intro a b ha hb
      rw [Subalgebra.coe_add,mul_add]; exact S.add_mem ha hb

theorem lin_pair {z w : R} {S : Subalgebra K F} (hs : R ≤ S) {c : F}
    (hz : c * z.val ∈ S) (hw : c * w.val ∈ S) :
    ∀ y ∈ Ideal.span {z} ⊔ Ideal.span {w}, c * y.val ∈ S := by
  intro y hy
  obtain ⟨a,b,hb,rfl⟩ := Ideal.mem_span_singleton_sup.mp hy
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hb
  rw [Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_mul,mul_add,mul_left_comm,
    ← mul_assoc c w.val]
  exact S.add_mem (S.mul_mem (hs a.2) hz) (S.mul_mem hw (hs d.2))

structure Divisor (R H : Subalgebra K F) (ev : A →ₐ[K] K) (t : A)
    (I J : Ideal R) (z : R) : Prop where
  hi : I ≠ 0
  hj : J ≠ 0
  hz : z ≠ 0
  product : I * J = Ideal.span {z}
  positive : 0 < finrank K (R ⧸ I)
  parameter : I ≤ den R t.val
  on_affine : ∀ y ∈ J, z.val⁻¹ * y.val ∈ outside A (RingHom.ker ev)
  on_other : ∀ y ∈ J, (t.val⁻¹ * z.val⁻¹) * y.val ∈ H

namespace Charts
variable [IsDedekindDomain A] [Algebra.FiniteType K A] (C : Charts H ev t)
include C

set_option maxHeartbeats 800000 in
theorem divisor [IsDedekindDomain (punctured H ev)] :
    ∃ (I J : Ideal (punctured H ev)) (z : punctured H ev), Divisor (punctured H ev) H ev t I J z := by
  let R := punctured H ev
  obtain ⟨z,hz,hw⟩ := C.fraction t
  let w : R := ⟨_,hw⟩
  let J : Ideal R := Ideal.span {z} ⊔ Ideal.span {w}
  have he : Ideal.span {z} ≤ J := le_sup_left
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr he
  rw [mul_comm] at hI
  have hn : Ideal.span {z} ≠ 0 := by simpa using hz
  have hi : I ≠ 0 := fun h => hn (by rw [hI,h,zero_mul])
  have hj : J ≠ 0 := fun h => hn (by rw [hI,h,mul_zero])
  have hz' : z.val ≠ 0 := fun h => hz (Subtype.ext h)
  have hd : I ≤ den R t.val := by
    intro a ha
    have hh : w ∈ J := le_sup_right (a := Ideal.span {z}) (Ideal.mem_span_singleton_self w)
    have ha' := Ideal.mul_mem_mul ha hh
    rw [← hI,Ideal.mem_span_singleton] at ha'
    obtain ⟨b,hb⟩ := ha'
    have he' : a.val * t.val = b.val := by
      apply mul_left_cancel₀ hz'
      rw [mul_left_comm,show z.val*t.val = w.val from rfl,← Subalgebra.coe_mul,hb,
        Subalgebra.coe_mul]
    change a.val * t.val ∈ R
    rw [he']; exact b.2
  have hp : I ≠ ⊤ := by
    intro h
    have ht : t.val ∈ R := den_mem.mp (top_unique (h ▸ hd))
    exact C.ne (C.constant t ht.2 C.atZero)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hp
  have := C.one_pole.finite_quot I hi
  refine ⟨I,J,z,hi,hj,hz,hI.symm,Module.finrank_pos,hd,?_,?_⟩
  · refine lin_pair (show R ≤ outside A (RingHom.ker ev) from inf_le_left) ?_ ?_
    · rw [inv_mul_cancel₀ hz']; exact Subalgebra.one_mem _
    · change z.val⁻¹ * (z.val*t.val) ∈ _
      rw [inv_mul_cancel_left₀ hz']; exact base_outside _ t.2
  · refine lin_pair (show R ≤ H from inf_le_right) ?_ ?_
    · rw [mul_assoc,inv_mul_cancel₀ hz',mul_one]; exact C.inv_mem
    · change t.val⁻¹*z.val⁻¹ * (z.val*t.val) ∈ H
      rw [mul_assoc,inv_mul_cancel_left₀ hz',inv_mul_cancel₀ C.nz]; exact H.one_mem

end Charts
end MO364658.Curve

namespace MO364658.Curve.Divisor
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A H R : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}
    {I J : Ideal R} {z : R} [IsDedekindDomain R] (D : Poles K R)
    (h : Divisor R H ev t I J z)
include h

omit [IsDedekindDomain R] in
theorem infinity (hle : R ≤ H) (n : ℕ) {x : F} (hx : x ∈ D.sections J z n) :
    t.val⁻¹ ^ n * x ∈ H := by
  obtain ⟨y,_,hy,rfl⟩ := D.mem_space.mp hx
  have he := power_mem _ _ h.on_other hle n y hy
  rwa [mul_pow,inv_pow z.val,mul_assoc] at he

theorem affine [IsNoetherianRing A] (ht : t.val ≠ 0) (hp : PoleAt R ev t)
    (hle : R ≤ outside A (RingHom.ker ev)) (n : ℕ) {x : F}
    (hx : x ∈ D.sections J z n) : x ∈ A := by
  obtain ⟨y,hy,hy',rfl⟩ := D.mem_space.mp hx
  have he := power_mem _ _ h.on_affine hle n y hy'
  rw [inv_pow] at he
  by_cases h0 : y = 0
  · rw [h0,Subalgebra.coe_zero,mul_zero]; exact A.zero_mem
  obtain ⟨a,ha,he'⟩ := hp.2 (z^n) (pow_ne_zero _ h.hz)
  rw [Subalgebra.coe_pow,D.pole_pow h.hz] at he'
  obtain ⟨c,hc⟩ := hp.at_ge ((D.mem h0 _).mp hy)
  have hv := hc.div he' ha
  rw [mul_inv, mul_mul_mul_comm _ _ y.val,inv_mul_cancel₀ (pow_ne_zero _ ht),mul_one] at hv
  exact regular_point he hv

theorem scaled_num (n : ℕ) {x : F} (hx : I ^ n ≤ den R x) :
    ∃ y ∈ J^n, y.val = z.val^n*x := by
  have hz : z ∈ I := Ideal.mul_le_left (J := J) (h.product.symm ▸ Ideal.mem_span_singleton_self z)
  have hy : z.val^n*x ∈ R := by
    rw [← Subalgebra.coe_pow]
    exact hx (Ideal.pow_mem_pow hz n)
  let y : R := ⟨_,hy⟩
  refine ⟨y,?_,rfl⟩
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_left (pow_ne_zero n h.hi)).mp
  rw [Ideal.dvd_iff_le,← mul_pow,h.product,Ideal.span_singleton_pow,mul_comm _ (Ideal.span {y})]
  intro b hb
  obtain ⟨a,ha,hb⟩ := Ideal.mem_span_singleton_mul.mp hb
  rw [← hb]
  let w : R := ⟨_,hx ha⟩
  apply Ideal.mem_span_singleton.mpr
  refine ⟨w,Subtype.ext ?_⟩
  change z.val^n*x*a.val = (z^n).val*(a.val*x)
  rw [Subalgebra.coe_pow,mul_assoc,mul_comm x]

theorem bounded (hp : PoleAt R ev t) (x : A) (n : ℕ) (hn : I^n ≤ den R x.val) :
    x.val ∈ D.sections J z n := by
  obtain ⟨y,hy,he⟩ := h.scaled_num n hn
  have hz : z.val ≠ 0 := fun hh => h.hz (Subtype.ext hh)
  refine D.mem_space.mpr ⟨y,?_,hy,by rw [he,inv_mul_cancel_left₀ (pow_ne_zero _ hz)]⟩
  by_cases hy' : y = 0
  · rw [hy']; exact Submodule.zero_mem _
  obtain ⟨c,_,hc⟩ := hp.2 (z^n) (pow_ne_zero n h.hz)
  rw [Subalgebra.coe_pow,D.pole_pow h.hz] at hc
  apply (D.mem hy' _).mpr
  have hv : Value ev (y.val * t.val ^ (n*pole K z)) (c*ev x) := by
    rw [he,mul_right_comm]
    exact hc.mul (Value.regular ev x)
  exact (hp.lower hv hy').1

theorem parameter_pow (hp : PoleAt R ev t) (n : ℕ) : (t^n).val ∈ D.sections J z n := by
  refine h.bounded D hp _ _ ?_
  intro b hb
  have h' : ∀ y ∈ I, t.val*y.val ∈ R := by
    intro y hy
    rw [mul_comm]; exact h.parameter hy
  change b.val*(t^n).val ∈ R
  rw [mul_comm,Subalgebra.coe_pow]
  exact power_mem R R h' le_rfl n _ hb

theorem covers [IsFractionRing R F] (C : Charts H ev t) (hp : PoleAt R ev t) (x : A) :
    ∃ n, x.val ∈ D.sections J z n := by
  have hle : Algebra.adjoin K {t.val} ≤ outside R I :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_outside.mpr (h.parameter.trans Ideal.le_radical)))
  have hx : IsIntegral (outside R I) x.val :=
    RingHom.IsIntegralElem.of_comp (f := (Subalgebra.inclusion hle).toRingHom)
      (g := algebraMap (outside R I) F) (C.integral x)
  obtain ⟨n,hn⟩ := mem_outside_pow.mp (integral_outside hx)
  exact ⟨n,h.bounded D hp x n hn⟩

end MO364658.Curve.Divisor

namespace MO364658.Tube
open Curve Filter Module MvPolynomial
variable {p : ℕ} [Fact p.Prime] {S σ : Type} [CommRing S] [Algebra ℚ_[p] S]
    {F : Type} [Field F] [Algebra ℚ_[p] F] {A H : Subalgebra ℚ_[p] F}
    (t : Option σ → S) (π : S →ₐ[ℚ_[p]] A)
    {X : Scheme.{0}} [IsIntegral X] {f : X ⟶ Spec (.of ℚ_[p])}
    {o : Spec (.of ℚ_[p]) ⟶ X}

def WindowLifts (H : Subalgebra ℚ_[p] F) (f : X ⟶ Spec (.of ℚ_[p]))
    (o : Spec (.of ℚ_[p]) ⟶ X) (ev : S →ₐ[ℚ_[p]] ℚ_[p]) : Prop :=
  ∀ᶠ h : ℕ in atTop, ∀ a ∈ window H (π (t none)) h, ∃ x : S, π x = a ∧
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ,
      Nonempty (Projective.Extension f o ev (weighted p t (x + (p : S)^(l+1) * t none ^ h) h n))

variable [Finite σ] [Algebra.FiniteType ℚ_[p] S] [IsDomain S]
    [IsProper f] [Smooth f] [GeometricallyIntegral f]
    [IsDedekindDomain A] [IsFractionRing A F] [IsIntegrallyClosed H]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3800 in
theorem model_charts (hfo : o ≫ f = 𝟙 _)
    (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span (Set.range fun i => t (some i)))
    (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (ht : ∀ i, ev (t i) = 0)
    (hpar : Parameters ev.toRingHom t)
    (ha : ∀ x : S, approx (eval₂Hom (algebraMap ℚ_[p] S) t) (RingHom.ker ev ^ 2) x)
    (v : A →ₐ[ℚ_[p]] ℚ_[p]) (hv : v.comp π = ev)
    (C : Charts H v (π (t none))) (hl : WindowLifts t π H f o ev) : HasModel f o := by
  have : Algebra.FiniteType ℚ_[p] A := Algebra.FiniteType.of_surjective π hs
  let R := punctured H v
  have hR : IsDedekindDomain R := C.domain
  have hF : IsFractionRing R F := fractions_from C.fraction
  obtain ⟨hp,⟨D⟩⟩ := C.one_pole.poles
  obtain ⟨I,J,z,h⟩ := C.divisor
  obtain ⟨s,w,hw,hden⟩ := dense_generators ev t ha
  have he : ∀ x : F, x ∈ A ↔ ∃ n, x ∈ D.sections J z n := by
    intro x
    constructor
    · exact fun hx => h.covers D C hp ⟨x,hx⟩
    · rintro ⟨n,hn⟩
      exact h.affine D C.nz hp inf_le_left n hn
  refine model_algebraic D t w π hfo h.hi h.hj h.positive h.hz h.product he hs hk ev ht hw
    hpar hden (frac A) v hv hp (hpar.curve ha π hs hk.le v hv) ?_
  unfold Lifts
  unfold WindowLifts at hl
  filter_upwards [hl] with n hn
  intro x hx
  let y : A := ⟨x,(he _).mpr ⟨n,hx⟩⟩
  obtain ⟨b,hb,hb'⟩ := hn y (h.infinity D inf_le_right n hx)
  refine ⟨b,t none ^ n,congrArg Subtype.val hb,?_,hb'⟩
  rw [map_pow]
  exact h.parameter_pow D hp n

end MO364658.Tube

namespace MO364658.Curve.Charts
open Module Filter
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A H : Subalgebra K F} {ev : A →ₐ[K] K} {t : A}
    (C : Charts H ev t)
include C

theorem lower {n m : ℕ} {x : A} (hx : t^m * x ∈ window H t (n+m)) :
    x ∈ window H t n := by
  change t.val⁻¹^(n+m) * (t^m*x).val ∈ H at hx
  rw [Subalgebra.coe_mul,Subalgebra.coe_pow,pow_add,inv_pow t.val m,
    mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero m C.nz)] at hx
  exact hx

variable [IsDedekindDomain A] [Algebra.FiniteType K A]

theorem finite_window (n : ℕ) : FiniteDimensional K (window H t n) := by
  let I := Ideal.span {t^(n+1)}
  have : FiniteDimensional K (A ⧸ I) := affine_quotient K _ (by
    simpa [I] using pow_ne_zero (n+1) C.ne)
  apply Module.Finite.of_injective ((Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (window H t n))
  intro x y e
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
    (show Ideal.Quotient.mk I x.val = Ideal.Quotient.mk I y.val from e))
  rw [pow_succ,mul_assoc] at hz
  have ht : t*z ∈ window H t 0 := by
    apply C.lower (m := n)
    rw [zero_add,← hz]
    exact (window H t n).sub_mem x.2 y.2
  change t.val⁻¹^0 * (t*z).val ∈ H at ht
  rw [pow_zero,one_mul] at ht
  have h0 := C.constant (t*z) ht (by rw [map_mul,C.atZero,zero_mul])
  exact Subtype.ext (sub_eq_zero.mp (by rw [hz,h0,mul_zero]))

theorem eventually_bounds (L : ℕ → Submodule K A) (mono : Monotone L)
    (step : ∀ n, ∀ a ∈ L n, t*a ∈ L (n+1))
    (l : ∀ x : A, ∃ n, x ∈ L n)
    (r : ∀ x : A, ∀ q, x ∈ window H t q → ∃ n, t^n*x ∈ L (q+n)) (q : ℕ) :
    ∃ m, window H t q ≤ L (q+m) ∧ ∀ x ∈ window H t q, t^m*x ∈ L (q+m) := by
  have fg := Module.Finite.iff_fg.mp (C.finite_window q)
  obtain ⟨s,hs⟩ := fg
  have h : ∀ x : s, ∀ᶠ m : ℕ in atTop, x.val ∈ L (q+m) ∧ t^m*x.val ∈ L (q+m) := by
    intro x
    obtain ⟨a,ha⟩ := l x.val
    obtain ⟨b,hb⟩ := r x.val q (by rw [← hs]; exact Submodule.subset_span x.2)
    filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b] with m hm hm'
    refine ⟨mono (by omega) ha,?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm'
    clear hm hm'
    induction k with
    | zero => exact hb
    | succ k ih =>
      rw [← Nat.add_assoc b,← Nat.add_assoc q,pow_succ',mul_assoc]
      exact step _ _ ih
  obtain ⟨m,hm⟩ := (eventually_all.mpr h).exists
  refine ⟨m,by rw [← hs]; exact Submodule.span_le.mpr fun x hx => (hm ⟨x,hx⟩).1,?_⟩
  let f := LinearMap.mul K A (t^m)
  have hle : window H t q ≤ (L (q+m)).comap f := by
    rw [← hs]
    exact Submodule.span_le.mpr fun x hx => (hm ⟨x,hx⟩).2
  exact fun x hx => hle hx

theorem lift_windows (L : ℕ → Submodule K A) (mono : Monotone L)
    (step : ∀ n, ∀ a ∈ L n, t*a ∈ L (n+1))
    (l : ∀ x : A, ∃ n, x ∈ L n)
    (r : ∀ x : A, ∀ q, x ∈ window H t q → ∃ n, t^n*x ∈ L (q+n)) :
    ∀ᶠ n : ℕ in atTop, window H t n ≤ L n := by
  obtain ⟨q,hq⟩ := C.onto_mod
  obtain ⟨m,h1,h2⟩ := C.eventually_bounds L mono step l r q
  have haux : ∀ k : ℕ, ∀ x ∈ window H t (q+k), t^m*x ∈ L (q+k+m) := by
    intro k
    induction k with
    | zero => exact h2
    | succ k ih =>
      intro x hx
      obtain ⟨y,hy,hxy⟩ := hq x
      obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hxy
      have h : z ∈ window H t (q+k) := by
        apply C.lower (m := 1)
        rw [pow_one,← hz,Nat.add_assoc]
        exact Submodule.sub_mem _ hx (C.increases (by omega) hy)
      rw [← sub_add_cancel x y,hz,mul_add,mul_left_comm,show q+k.succ+m = q+k+m+1 by omega]
      exact Submodule.add_mem _ (step _ _ (ih _ h)) (mono (by omega) (h2 _ hy))
  have Hm : ∀ d i : ℕ, d+i = m → ∀ k ≥ m, ∀ x ∈ window H t (q+k+d),
      t^i*x ∈ L (q+k+d+i) := by
    intro d
    induction d with
    | zero =>
      intro i hi k hk x hx
      rw [zero_add] at hi
      subst i
      exact haux k x hx
    | succ d ih =>
      intro i hi k hk x hx
      obtain ⟨y,hy,hxy⟩ := hq x
      obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hxy
      have h : z ∈ window H t (q+k+d) := by
        apply C.lower (m := 1)
        rw [pow_one,← hz,Nat.add_assoc]
        exact Submodule.sub_mem _ hx (C.increases (by omega) hy)
      have hb : t^i*y ∈ L (q+k+d.succ+i) := by
        have he : t^i*y ∈ L (q+m+i) := by
          clear hi
          induction i with
          | zero => rw [pow_zero,one_mul]; exact h1 hy
          | succ i ih' =>
            rw [pow_succ',mul_assoc,← Nat.add_assoc]
            exact step _ _ ih'
        exact mono (by omega) he
      rw [← sub_add_cancel x y,hz,mul_add,← mul_assoc,← pow_succ]
      exact Submodule.add_mem _ (by rw [show q+k+d.succ+i = q+k+d+(i+1) by omega]
                                    exact ih _ (by omega) _ hk _ h) hb
  filter_upwards [eventually_ge_atTop (q+m+m)] with n hn
  have he : n = q+(n-q-m)+m := by omega
  rw [he]
  intro x hx
  simpa using Hm m 0 rfl (n-q-m) (by omega) x hx

end MO364658.Curve.Charts

namespace MO364658.Geo
open TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X]

def loc (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

def reg (U : X.Opens) : Subring X.functionField :=
  ⨅ x : U, loc x.val

theorem mem_reg {U : X.Opens} {a : X.functionField} :
    a ∈ reg U ↔ ∀ x ∈ U, a ∈ loc x := by
  rw [reg,Subring.mem_iInf]
  exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h _ x.2⟩

theorem gen_mem (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

theorem germ_mem {U : X.Opens} [Nonempty U] (f : Γ(X,U)) :
    X.germToFunctionField U f ∈ reg U := by
  apply mem_reg.mpr
  intro x hx
  exact ⟨X.presheaf.germ U x hx f,X.algebraMap_germ_eq_germToFunctionField hx f⟩

theorem germ_map {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ⟶ U) (f : Γ(X,U)) :
    X.germToFunctionField V (X.presheaf.map h.op f) = X.germToFunctionField U f :=
  X.presheaf.germ_res_apply h (genericPoint X) (gen_mem V) f

theorem local_rep {U : X.Opens} {x : X} (hx : x ∈ U) {a : X.functionField} (ha : a ∈ loc x) :
    ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧ ∃ f : Γ(X,V), ∃ _ : Nonempty V,
      X.germToFunctionField V f = a := by
  obtain ⟨b,rfl⟩ := ha
  obtain ⟨W,hw,c,rfl⟩ := X.presheaf.exists_germ_eq b
  have : Nonempty W := ⟨x,hw⟩
  have : Nonempty (W ⊓ U : X.Opens) := ⟨x,hw,hx⟩
  let i : W ⊓ U ⟶ W := homOfLE inf_le_left
  exact ⟨W ⊓ U,⟨hw,hx⟩,inf_le_right,X.presheaf.map i.op c,‹_›,
    (germ_map i c).trans (X.algebraMap_germ_eq_germToFunctionField hw c).symm⟩

theorem isOpen_loc (a : X.functionField) : IsOpen {x : X | a ∈ loc x} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨V,hv,_,f,h,rfl⟩ := local_rep (U := ⊤) (x := x) trivial (a := a) hx
  exact ⟨V,fun y hy => mem_reg.mp (germ_mem f) y hy,V.isOpen,hv⟩

theorem germ_surj {U : X.Opens} [Nonempty U] {a : X.functionField} (ha : a ∈ reg U) :
    ∃ f : Γ(X,U), X.germToFunctionField U f = a := by
  choose V hv hi h using fun x : U => local_rep x.2 (mem_reg.mp ha x x.2)
  have hn : ∀ i, Nonempty (V i) := fun i => ⟨i,hv i⟩
  choose f hf using h
  have he (i : U) : X.germToFunctionField (V i) (f i) = a := (hf i).choose_spec
  have hc : U ≤ ⨆ i, V i := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hv _⟩
  have compat : TopCat.Presheaf.IsCompatible X.presheaf V f := by
    intro i j
    have : Nonempty (V i ⊓ V j : X.Opens) := ⟨genericPoint X,gen_mem _,gen_mem _⟩
    apply X.germToFunctionField_injective (V i ⊓ V j)
    rw [germ_map,germ_map,he,he]
  obtain ⟨b,hb,_⟩ := X.sheaf.existsUnique_gluing' V U (fun i => homOfLE (hi i)) hc f compat
  let i := Classical.arbitrary U
  have := hn i
  refine ⟨b,?_⟩
  rw [← germ_map (homOfLE (hi i)) b]
  exact (congrArg (X.germToFunctionField (V i)) (hb i)).trans (he i)

def ringEquiv (U : X.Opens) [Nonempty U] : Γ(X,U) ≃+* reg U :=
  RingEquiv.ofBijective ((X.germToFunctionField U).hom.codRestrict _ (fun f => germ_mem f))
    ⟨fun _ _ h => X.germToFunctionField_injective U (congrArg Subtype.val h),by
      intro f
      obtain ⟨a,ha⟩ := germ_surj f.2
      exact ⟨a,Subtype.ext ha⟩⟩

theorem val_ringEquiv (U : X.Opens) [Nonempty U] (f : Γ(X,U)) :
    (ringEquiv U f).val = X.germToFunctionField U f := rfl

theorem basic_iff {U : X.Opens} [Nonempty U] (f : Γ(X,U)) {x : X} (hx : x ∈ U) :
    x ∈ X.basicOpen f ↔ X.germToFunctionField U f ≠ 0 ∧
      (X.germToFunctionField U f)⁻¹ ∈ loc x := by
  rw [X.mem_basicOpen _ _ hx,← X.algebraMap_germ_eq_germToFunctionField hx]
  let j := algebraMap (X.presheaf.stalk x) X.functionField
  constructor
  · intro h
    have hv := (h.map j).ne_zero
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp h
    exact ⟨hv,y,eq_inv_of_mul_eq_one_right (by rw [← map_mul,hy,map_one])⟩
  · rintro ⟨hn,y,hy⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨y,IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_⟩
    rw [map_mul,hy,mul_inv_cancel₀ hn,map_one]

end
end MO364658.Geo

namespace MO364658.Geo
open TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] (f : X ⟶ Spec (.of K))

def base : K →+* X.functionField :=
  (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f)).hom

theorem base_at (x : X) (b : K) : base f b ∈ loc x := by
  let a := Spec.preimage (X.fromSpecStalk x ≫ f)
  let g := X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (show x ∈ Set.univ from trivial))
  have e : a ≫ g = Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_preimage,← Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact ⟨a b,congrArg (fun a => a.hom b) e⟩

theorem base_reg (U : X.Opens) (b : K) : base f b ∈ reg U :=
  mem_reg.mpr fun x _ => base_at f x b

variable [UniversallyClosed f]

theorem centre_exists (V : ValuationSubring X.functionField)
    (hV : ∀ b, base f b ∈ V) : ∃ x : X, loc x ≤ V.toSubring ∧
      ∀ a : X.functionField, a ≠ 0 → a⁻¹ ∈ loc x → a ∈ V → a ∈ loc x := by
  let u := CommRingCat.ofHom (algebraMap V X.functionField)
  let a := X.fromSpecStalk (genericPoint X)
  let j := CommRingCat.ofHom ((base f).codRestrict V.toSubring hV)
  have eq : a ≫ f = Spec.map u ≫ Spec.map j := by
    rw [← Spec.map_comp]
    exact (Spec.map_preimage _).symm
  have h : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  let S : ValuativeCommSq f := ⟨V,X.functionField,a,Spec.map j,⟨eq⟩⟩
  have hl : S.commSq.HasLift := h.1 S
  let b : Spec (.of V) ⟶ X := S.commSq.lift
  let x := b (IsLocalRing.closedPoint V)
  let d := Scheme.stalkClosedPointTo b
  let g := X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (show x ∈ Set.univ from trivial))
  have he : d ≫ u = g := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk x),Spec.map_comp,Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact S.commSq.fac_left
  have hw (c : X.presheaf.stalk x) : (d c).val = algebraMap (X.presheaf.stalk x) X.functionField c :=
    congrArg (fun a => a.hom c) he
  refine ⟨x,?_,?_⟩
  · rintro _ ⟨c,rfl⟩
    rw [← hw]
    exact (d c).2
  · rintro y hy ⟨c,hc⟩ hv
    have hu : IsUnit (d c) := isUnit_iff_exists_inv.mpr ⟨⟨y,hv⟩,Subtype.ext (by
      change (d c).val * y = 1
      rw [hw,hc,inv_mul_cancel₀ hy])⟩
    obtain ⟨e,he'⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map d.hom c hu)
    refine ⟨e,?_⟩
    have ht := congrArg (algebraMap (X.presheaf.stalk x) X.functionField) he'
    rw [map_mul,hc,map_one] at ht
    exact mul_left_cancel₀ (inv_ne_zero hy) (ht.trans (inv_mul_cancel₀ hy).symm)

include f in
theorem affine_by_val (U : X.Opens) [Nonempty U]
    (h : ∀ x : X, ∃ b : Γ(X,U), X.germToFunctionField U b ≠ 0 ∧
      (X.germToFunctionField U b)⁻¹ ∈ loc x ∧ IsAffineOpen (X.basicOpen b)) : IsAffineOpen U := by
  choose b hb hl ha using h
  refine isAffineOpen_of_isAffineOpen_basicOpen U (Set.range b) ?_ ?_
  · let I := Ideal.span (Set.range b)
    let e := ringEquiv U
    by_contra hi
    have hI : I.map e.toRingHom ≠ ⊤ := by
      intro he
      have hc := congrArg (Ideal.comap e.toRingHom) he
      rw [Ideal.comap_map_of_bijective _ (show Function.Bijective e.toRingHom from e.bijective),Ideal.comap_top] at hc
      exact hi hc
    obtain ⟨V,hV,hv⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    obtain ⟨x,hx,_⟩ := centre_exists f V (fun a => hV (base_reg f U a))
    have hn : X.germToFunctionField U (b x) ∈ V.nonunits :=
      hv ⟨e (b x),Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨x,rfl⟩),rfl⟩
    exact ((V.mem_nonunits_iff_or.mp hn).resolve_left (hb x)) (hx (hl x))
  · rintro _ ⟨x,rfl⟩
    exact ha x

end
end MO364658.Geo

namespace MO364658.Geo
open TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X]

def SectionOf (d : X → X.functionField) (a : X.functionField) : Prop :=
  ∀ x, a / d x ∈ loc x

structure Ample (X : Scheme.{0}) [IsIntegral X] where
  d : X → X.functionField
  nz : ∀ x, d x ≠ 0
  sec : ∀ x, SectionOf d (d x)
  V : X → X.Opens
  mem : ∀ x y, y ∈ V x ↔ d y / d x ∈ loc y
  aff : ∀ x, IsAffineOpen (V x)

theorem mul_ratio {F : Type} [Field F] {R : Subring F} {a b c : F} (hb : b ≠ 0)
    (h1 : a / b ∈ R) (h2 : b / c ∈ R) : a / c ∈ R := by
  have h := R.mul_mem h1 h2
  rwa [div_mul_div_cancel₀ hb] at h

namespace Ample
variable (D : Ample X)

theorem self (x : X) : x ∈ D.V x := (D.mem x x).mpr (D.sec x x)

def power (n : ℕ) (hn : n ≠ 0) : Ample X where
  d x := D.d x ^ n
  nz x := pow_ne_zero n (D.nz x)
  sec x y := by
    rw [← div_pow]
    exact (loc y).pow_mem (D.sec x y) n
  V := D.V
  mem x y := by
    rw [D.mem,← div_pow]
    refine ⟨fun h => (loc y).pow_mem h n,?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    intro h
    have hx := (loc y).mul_mem h ((loc y).pow_mem (D.sec x y) m)
    rw [pow_succ',mul_assoc,← mul_pow,div_mul_div_cancel₀ (D.nz x),
      div_self (D.nz y),one_pow,mul_one] at hx
    exact hx
  aff := D.aff

def S (a : X.functionField) := SectionOf D.d a

theorem chart_rel (a : X.functionField) (x y : X) (hy : y ∈ D.V x) :
    D.d y / a ∈ loc y ↔ D.d x / a ∈ loc y :=
  ⟨fun h => mul_ratio (D.nz y) (D.sec x y) h,
    fun h => mul_ratio (D.nz x) ((D.mem x y).mp hy) h⟩

def domain (a : X.functionField) : X.Opens where
  carrier := {x | D.d x / a ∈ loc x}
  is_open' := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    exact ⟨D.V x ∩ {y | D.d x / a ∈ loc y},
      fun y hy => (D.chart_rel a x y hy.1).mpr hy.2,
      (D.V x).isOpen.inter (isOpen_loc _),D.self x,hx⟩

theorem mem_domain (a : X.functionField) (x : X) :
    x ∈ D.domain a ↔ D.d x / a ∈ loc x := Iff.rfl

theorem domain_d (x : X) : D.domain (D.d x) = D.V x := by
  ext y
  exact (D.mem x y).symm

theorem domain_ne {a : X.functionField} (ha : a ≠ 0) : Nonempty (D.domain a) := by
  obtain ⟨V,_,b,hb,h,_⟩ := exists_isUnit_germ_eq X
    (D.d (genericPoint X) / a) (div_ne_zero (D.nz _) ha)
  exact ⟨genericPoint X,(D.mem_domain _ _).mpr
    (h ▸ mem_reg.mp (germ_mem b) _ (gen_mem V))⟩

theorem ratio_reg {a b : X.functionField} (hb : D.S b) : b/a ∈ reg (D.domain a) :=
  mem_reg.mpr fun x hx => mul_ratio (D.nz x) (hb x) hx

theorem basic_domain {a b : X.functionField} (ha : D.S a) (hna : a ≠ 0) (hnb : b ≠ 0)
    [Nonempty (D.domain a)] (r : Γ(X,D.domain a)) (hr : X.germToFunctionField _ r = b/a) :
    X.basicOpen r = D.domain b ⊓ D.domain a := by
  ext x
  constructor
  · intro hx
    have h := X.basicOpen_le r hx
    have hi := ((basic_iff r h).mp hx).2
    rw [hr,inv_div] at hi
    exact ⟨mul_ratio hna h hi,h⟩
  · rintro ⟨hb,h⟩
    change x ∈ X.basicOpen r
    rw [basic_iff r h,hr,inv_div]
    exact ⟨div_ne_zero hnb hna,mul_ratio (D.nz x) (ha x) hb⟩

theorem affine {K : Type} [Field K] (f : X ⟶ Spec (.of K)) [UniversallyClosed f]
    {a : X.functionField} (ha : D.S a) (hn : a ≠ 0) : IsAffineOpen (D.domain a) := by
  have := D.domain_ne hn
  apply affine_by_val f
  intro x
  obtain ⟨b,hb⟩ := germ_surj (D.ratio_reg (a := a) (D.sec x))
  refine ⟨b,by rw [hb]; exact div_ne_zero (D.nz x) hn,by rw [hb,inv_div]; exact ha x,?_⟩
  have := D.domain_ne (D.nz x)
  obtain ⟨r,hr⟩ := germ_surj (D.ratio_reg (a := D.d x) ha)
  rw [D.basic_domain ha hn (D.nz x) b hb,inf_comm,← D.basic_domain (D.sec x) (D.nz x) hn r hr]
  exact (show IsAffineOpen (D.domain (D.d x)) by rw [D.domain_d]; exact D.aff x).basicOpen _

end Ample
end
end MO364658.Geo

namespace MO364658.Geo.Ample
open TopologicalSpace Projective MvPolynomial
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] (D : Ample B)
    {K : Type} [Field K] (f : B ⟶ Spec (.of K)) [UniversallyClosed f]
    {I R : Type} [CommRing R]

include f in
theorem system (α : B ⟶ Spec (.of R)) (a : I → B.functionField)
    (hs : ∀ i, D.S (a i)) (hn : ∀ i, a i ≠ 0)
    (hc : ∀ x : B, ∃ i, x ∈ D.domain (a i)) :
    ∃ E : Projective.System α I, E.V = (fun i => D.domain (a i)) ∧ E.x = a := by
  let V i := D.domain (a i)
  have hv : ∀ i, Nonempty (V i) := fun i => D.domain_ne (hn i)
  have ha : ∀ i, IsAffineOpen (V i) := fun i => D.affine f (hs i) (hn i)
  choose y hy using fun (i j : I) => germ_surj (U := V i) (D.ratio_reg (hs j))
  let u : ∀ i : I, PolyAt R i →+* Γ(B,V i) := fun i =>
    eval₂Hom (Spec.preimage ((ha i).fromSpec ≫ α)).hom (fun j => y i j.val)
  have hx (i j : I) : B.germToFunctionField (V i) (u i (coord R i j)) = a j / a i := by
    by_cases h : j = i
    · subst j
      rw [coord_self,map_one,map_one,div_self (hn i)]
    rw [coord_ne _ _ _ h]
    unfold u
    rw [eval₂Hom_X']
    exact hy i j
  have he : ⨆ i, V i = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr (hc x)
  refine ⟨⟨V,ha,hv,he,u,fun i r => eval₂Hom_C _ _ _,a,hn,?_,?_⟩,rfl,rfl⟩
  · intro i j
    rw [hx,mul_div_cancel₀ _ (hn i)]
  · intro i j
    exact D.basic_domain (hs i) (hn i) (hn j) _ (hx i j)

def index (I : Type) : Coords (none : Option I) ≃ I :=
  { toFun := fun x => x.val.get (Option.ne_none_iff_isSome.mp x.2)
    invFun := fun x => ⟨some x,by simp⟩
    left_inv := by rintro ⟨_|x,h⟩; exact (h rfl).elim; rfl
    right_inv := fun _ => rfl }

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℚ_[p] A]
    {π : B ⟶ Spec (.of ℚ_[p])} {o : Spec (.of ℚ_[p]) ⟶ B}

theorem extension [UniversallyClosed π] [Finite I] (U : B.Opens) [Nonempty U]
    (hU : IsAffineOpen U) (e : A ≃+* Γ(B,U)) (ev : A →ₐ[ℚ_[p]] ℚ_[p])
    (u : MvPolynomial I ℤ_[p] →+* A)
    (ho : o = Spec.map (CommRingCat.ofHom (ev.toRingHom.comp e.symm.toRingHom)) ≫ hU.fromSpec)
    (h1 : D.S 1) (hu : D.domain 1 = U)
    (hC : ∀ r, e (u (C r)) = Spec.preimage (hU.fromSpec ≫ π ≫ generic p) r)
    (a : I → B.functionField) (hx : ∀ i, B.germToFunctionField U (e (u (X i))) = a i)
    (hs : ∀ i, D.S (a i)) (hn : ∀ i, a i ≠ 0)
    (hc : ∀ x : B, x ∉ U → ∃ i, x ∈ D.domain (a i)) :
    Nonempty (Extension π o ev u) := by
  let b (i : Option I) := i.elim (1 : B.functionField) a
  have hs' : ∀ i, D.S (b i) := by rintro (_|i); exact h1; exact hs i
  have hn' : ∀ i, b i ≠ 0 := by rintro (_|i); exact one_ne_zero; exact hn i
  have hc' (x : B) : ∃ i, x ∈ D.domain (b i) := by
    by_cases h : x ∈ U
    · exact ⟨none,hu.symm ▸ h⟩
    obtain ⟨i,hi⟩ := hc x h
    exact ⟨some i,hi⟩
  obtain ⟨E,hV,he⟩ := D.system π (π ≫ generic p) b hs' hn' hc'
  have h0 : E.V none = U := by rw [hV]; exact hu
  clear hu
  subst U
  refine ⟨⟨Option I,inferInstance,none,index I,E,e,?_,ho⟩⟩
  apply MvPolynomial.ringHom_ext
  · intro r
    change E.u none (C r) = e (u (renameEquiv ℤ_[p] (index I) (C r)))
    rw [E.scalars,renameEquiv_apply,rename_C,hC]
  · intro i
    obtain ⟨i,rfl⟩ := (index I).symm.surjective i
    have := E.nonempty none
    apply B.germToFunctionField_injective (E.V none)
    have h := E.expressions none (some i)
    rw [he,coord_ne _ _ _ (Option.some_ne_none i)] at h
    change a i = 1 * _ at h
    rw [one_mul] at h
    rw [RingHom.comp_apply,RingHom.comp_apply]
    change _ = B.germToFunctionField _ (e (u (renameEquiv ℤ_[p] (index I)
      (X ((index I).symm i)))))
    rw [renameEquiv_apply,rename_X,Equiv.apply_symm_apply,hx]
    exact h.symm

end
end MO364658.Geo.Ample

namespace MO364658.Geo
open TopologicalSpace Filter
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {a b : B.functionField}

theorem clear_basic (U : B.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (f : Γ(B,U)) [Nonempty (B.basicOpen f)] (hb : b ∈ reg (B.basicOpen f)) :
    ∃ n : ℕ, b * (B.germToFunctionField U f)^n ∈ reg U := by
  obtain ⟨c,rfl⟩ := germ_surj hb
  let i : B.basicOpen f ⟶ U := homOfLE (B.basicOpen_le f)
  let j := B.presheaf.map i.op
  let := j.hom.toAlgebra
  have := hU.isLocalization_of_eq_basicOpen f i rfl
  obtain ⟨n,y,e⟩ := IsLocalization.Away.surj f c
  have he : c * j f ^ n = j y := e
  refine ⟨n,?_⟩
  rw [← germ_map i f,← map_pow,← map_mul,he,germ_map]
  exact germ_mem _

namespace Ample
variable (D : Ample B)

def bounded (n : ℕ) (a : B.functionField) : Prop := ∀ x, a / D.d x ^ n ∈ loc x

theorem bounded.mono {D : Ample B} (h : D.S 1) {m n : ℕ} (hm : D.bounded m a) (hle : m ≤ n) :
    D.bounded n a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  intro x
  have hv := (loc x).mul_mem (hm x) ((loc x).pow_mem (h x) k)
  rwa [div_pow,one_pow,div_mul_div_comm,mul_one,← pow_add] at hv

theorem bounded.mul {D : Ample B} {m n : ℕ} (ha : D.bounded m a) (hb : D.bounded n b) :
    D.bounded (m+n) (a*b) := by
  intro x
  rw [pow_add,← div_mul_div_comm]
  exact (loc x).mul_mem (ha x) (hb x)

theorem bounded.pow {D : Ample B} (ha : D.S a) (n : ℕ) : D.bounded n (a^n) := by
  intro x
  rw [← div_pow]
  exact (loc x).pow_mem (ha x) n

theorem cover_clear (ha : D.S a) (hn : a ≠ 0) (hb : b ∈ reg (D.domain a)) (x : B) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ D.V x, b * a^n / D.d y ^ n ∈ loc y := by
  have := D.domain_ne (D.nz x)
  have := D.domain_ne hn
  obtain ⟨f,hf⟩ := germ_surj (D.ratio_reg (a := D.d x) ha)
  have he := D.basic_domain (D.sec x) (D.nz x) hn f hf
  have : Nonempty (B.basicOpen f) := by
    rw [he]; exact ⟨genericPoint B,gen_mem _,gen_mem _⟩
  have hU : IsAffineOpen (D.domain (D.d x)) := by rw [D.domain_d]; exact D.aff x
  obtain ⟨m,hm⟩ := clear_basic _ hU f (b := b)
    (mem_reg.mpr fun z hz => mem_reg.mp hb _ ((he.le hz).1))
  rw [hf] at hm
  filter_upwards [eventually_ge_atTop m] with n hmn
  intro y hy
  have h : D.d y / D.d x ∈ loc y := (D.mem x y).mp hy
  rw [← D.domain_d] at hy
  have hr : a / D.d x ∈ loc y := mul_ratio (D.nz y) (ha y) h
  have hs : b * (a / D.d x) ^ n ∈ loc y := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [pow_add,← mul_assoc]
    exact (loc y).mul_mem (mem_reg.mp hm y hy) ((loc y).pow_mem hr k)
  have hv := (loc y).mul_mem hs ((loc y).pow_mem (D.sec x y) n)
  rwa [mul_assoc,← mul_pow,div_mul_div_cancel₀ (D.nz x),div_pow,← mul_div_assoc] at hv

theorem clear [CompactSpace B] (ha : D.S a) (hn : a ≠ 0) (hb : b ∈ reg (D.domain a)) :
    ∃ n : ℕ, D.bounded n (b*a^n) := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (D.V x : Set B))
    (fun x => (D.V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,D.self x⟩)
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun x : s => D.cover_clear ha hn hb x).exists
  refine ⟨n,fun y => ?_⟩
  obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact hn ⟨x,hx⟩ y hy

theorem restrict {n : ℕ} (_ha : D.S a) (_hn : a ≠ 0) (hb : D.bounded n b) :
    b/a^n ∈ reg (D.domain a) := by
  apply mem_reg.mpr
  intro y hy
  have h : D.d y/a ∈ loc y := hy
  rw [← div_mul_div_cancel₀ (a := b) (c := a^n) (pow_ne_zero n (D.nz y)),← div_pow]
  exact (loc y).mul_mem (hb y) ((loc y).pow_mem h n)

theorem domain_power {n : ℕ} (hn : n ≠ 0) (ha : D.S a) (h : a ≠ 0) :
    (D.power n hn).domain (a^n) = D.domain a := by
  ext x
  change D.d x^n / a^n ∈ loc x ↔ D.d x/a ∈ loc x
  rw [← div_pow]
  refine ⟨?_,fun hx => (loc x).pow_mem hx n⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  intro hx
  have e := (loc x).mul_mem hx ((loc x).pow_mem (ha x) m)
  rwa [pow_succ',mul_assoc,← mul_pow,div_mul_div_cancel₀ h,
    div_self (D.nz x),one_pow,mul_one] at e

end Ample
end
end MO364658.Geo

namespace MO364658.Geo
open Filter TopologicalSpace
noncomputable section
variable {B : Scheme.{0}} {K : Type} [Field K] (f : B ⟶ Spec (.of K))

include f in
theorem finite_closed [IsProper f] {Z : Set B} (hZ : IsClosed Z)
    {U : B.Opens} (hu : IsAffineOpen U) (h : Z ⊆ U) : Z.Finite := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := B) ⟨Z,hZ⟩
  let j := I.subschemeι
  have hj : Set.range j = Z := by
    rw [show j = I.subschemeι from rfl,Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have e : j ⁻¹ᵁ U = ⊤ := top_unique fun x _ => h (hj ▸ Set.mem_range_self x)
  have hU := hu.preimage j
  rw [e] at hU
  have : IsAffine I.subscheme := by
    have : IsAffine (⊤ : I.subscheme.Opens) := hU
    exact .of_isIso I.subscheme.topIso.inv
  have : IsFinite (j ≫ f) := IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨inferInstance,inferInstance⟩
  have hf := (j ≫ f).finite_preimage_singleton (IsLocalRing.closedPoint K)
  rw [← hj,← Set.image_univ]
  exact (hf.subset (show Set.univ ⊆ (j ≫ f) ⁻¹' {IsLocalRing.closedPoint K} from
    fun _ _ => Subsingleton.elim _ _)).image j

variable [IsIntegral B]

theorem local_loc (x : B) : IsLocalRing (loc x) := by
  let g := algebraMap (B.presheaf.stalk x) B.functionField
  exact IsLocalRing.of_surjective' g.rangeRestrict g.rangeRestrict_surjective

include f in
theorem avoid (c : ℕ → K) (hc : Function.Injective c) (x : B)
    {a : B.functionField} (ha : a ∈ loc x) :
    ∀ᶠ l : ℕ in atTop, a + base f (c l) ≠ 0 ∧ (a + base f (c l))⁻¹ ∈ loc x := by
  let ι := (base f).codRestrict (loc x) (base_at f x)
  let b : loc x := ⟨a,ha⟩
  have := local_loc x
  have h : ∀ᶠ l : ℕ in atTop, IsUnit (b+ι (c l)) := by
    by_cases hh : ∀ l, IsUnit (b+ι (c l))
    · exact Eventually.of_forall hh
    push Not at hh
    obtain ⟨l,hl⟩ := hh
    filter_upwards [eventually_gt_atTop l] with m hm
    have hn := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hc.ne hm.ne'))).map ι
    rw [map_sub,← add_sub_add_left_eq_sub _ _ b,sub_eq_add_neg] at hn
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hn).resolve_right (fun hh => hl ((IsUnit.neg_iff _).mp hh))
  filter_upwards [h] with l hl
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hl
  have e : (a+base f (c l))*y.val = 1 := congrArg Subtype.val hy
  exact ⟨left_ne_zero_of_mul_eq_one e,(eq_inv_of_mul_eq_one_right e) ▸ y.2⟩

namespace Ample
variable (D : Ample B) {a r : B.functionField}

include f in
theorem perturb [IsProper f] {Z : Set B} (hZ : IsClosed Z)
    (hr : D.S r) (h0 : r ≠ 0) (hz : Z ⊆ D.domain r)
    {h : ℕ} (hh : h ≠ 0) (ha : D.bounded h a)
    (c : ℕ → K) (hc : Function.Injective c) :
    ∀ᶠ l in atTop, a + base f (c l)*r^h ≠ 0 ∧
      Z ⊆ (D.power h hh).domain (a + base f (c l)*r^h) := by
  let Y := Z ∪ {genericPoint B}
  have hv := D.domain_ne h0
  have hi : Y ⊆ D.domain r := Set.union_subset hz (Set.singleton_subset_iff.mpr (gen_mem _))
  have hf : Y.Finite := (finite_closed f hZ (D.affine f hr h0) hz).union (Set.finite_singleton _)
  have := hf.to_subtype
  have he := eventually_all.mpr fun x : Y =>
    avoid f c hc x.val (mem_reg.mp (D.restrict hr h0 ha) _ (hi x.2))
  filter_upwards [he] with l hl
  have hw : a/r^h + base f (c l) = (a+base f (c l)*r^h)/r^h := by
    rw [add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ h0)]
  have hn := (hl ⟨genericPoint B,Or.inr rfl⟩).1
  rw [hw] at hn
  refine ⟨(div_ne_zero_iff.mp hn).1,fun x hx => ?_⟩
  have hi' := (hl ⟨x,Or.inl hx⟩).2
  rw [hw,inv_div] at hi'
  exact mul_ratio (pow_ne_zero _ h0)
    (show D.d x^h / r^h ∈ loc x by rw [← div_pow]; exact (loc x).pow_mem (hz hx) h) hi'

end Ample
end
end MO364658.Geo

namespace MO364658.Geo
open Filter TopologicalSpace
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {D : Ample B} {f : B ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ B}
    {ev : A →ₐ[K] K}

structure Pointed (D : Ample B) (f : B ⟶ Spec (.of K)) (o : Spec (.of K) ⟶ B)
    (ev : A →ₐ[K] K) where
  one : D.S 1
  e : A ≃+* Γ(B,D.domain 1)
  aff : IsAffineOpen (D.domain 1)
  scalars : ∀ c : K, e (algebraMap K A c) = Spec.preimage (aff.fromSpec ≫ f) c
  origin : o = Spec.map (CommRingCat.ofHom (ev.toRingHom.comp e.symm.toRingHom)) ≫ aff.fromSpec

namespace Pointed
variable (P : Pointed D f o ev)

def j : A →+* B.functionField :=
  letI := D.domain_ne (a := 1) one_ne_zero
  (B.germToFunctionField (D.domain 1)).hom.comp P.e.toRingHom

theorem inj : Function.Injective P.j := by
  have := D.domain_ne (a := 1) one_ne_zero
  exact (B.germToFunctionField_injective _).comp P.e.injective

theorem scalar (c : K) : P.j (algebraMap K A c) = base f c := by
  have := D.domain_ne (a := 1) one_ne_zero
  change B.germToFunctionField _ (P.e _) = _
  rw [P.scalars]
  have he : Spec.preimage (P.aff.fromSpec ≫ f) ≫ B.germToFunctionField (D.domain 1) =
      Spec.preimage (B.fromSpecStalk (genericPoint B) ≫ f) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_preimage,← Category.assoc,Projective.generic_fromSpec]
  exact congrArg (fun g => g.hom c) he

theorem mem (x : A) : P.j x ∈ reg (D.domain 1) := by
  have := D.domain_ne (a := 1) one_ne_zero
  exact germ_mem (P.e _)

theorem surj {a : B.functionField} (ha : a ∈ reg (D.domain 1)) :
    ∃ x : A, P.j x = a := by
  have := D.domain_ne (a := 1) one_ne_zero
  obtain ⟨y,rfl⟩ := germ_surj ha
  obtain ⟨x,rfl⟩ := P.e.surjective y
  exact ⟨x,rfl⟩

def L (n : ℕ) : Submodule K A where
  carrier := {x | D.bounded n (P.j x)}
  zero_mem' := by intro x; rw [map_zero,zero_div]; exact (loc x).zero_mem
  add_mem' := by
    intro a b ha hb x
    rw [map_add,add_div]
    exact (loc x).add_mem (ha x) (hb x)
  smul_mem' := by
    intro c a ha x
    rw [Algebra.smul_def,map_mul,P.scalar,mul_div_assoc]
    exact (loc x).mul_mem (base_at f _ _) (ha x)

theorem mono : Monotone P.L := fun _ _ h _ hx => Ample.bounded.mono P.one hx h

theorem step {t : A} (ht : D.S (P.j t)) (n : ℕ) (a : A) (ha : a ∈ P.L n) :
    t*a ∈ P.L (n+1) := by
  show D.bounded (n+1) (P.j (t*a))
  rw [mul_comm,map_mul]
  exact Ample.bounded.mul ha (show D.bounded 1 (P.j t) by
    intro x; rw [pow_one]; exact ht x)

theorem exhaust [CompactSpace B] (x : A) : ∃ n, x ∈ P.L n := by
  obtain ⟨n,hn⟩ := D.clear P.one one_ne_zero (P.mem x)
  rw [one_pow,mul_one] at hn
  exact ⟨n,hn⟩

theorem exhaust_other [CompactSpace B] {t : A} (ht : D.S (P.j t)) (hnt : P.j t ≠ 0)
    {b : B.functionField} (hb : b ∈ reg (D.domain (P.j t))) :
    ∃ n, ∃ x ∈ P.L n, P.j x = b * P.j t ^ n := by
  obtain ⟨n,hn⟩ := D.clear ht hnt hb
  have hi := D.restrict P.one one_ne_zero hn
  rw [one_pow,div_one] at hi
  obtain ⟨x,hx⟩ := P.surj hi
  exact ⟨n,x,show D.bounded n _ by rw [hx]; exact hn,hx⟩

end Pointed
end
end MO364658.Geo

namespace MO364658.Geo.Pointed
open Filter TopologicalSpace Tube MvPolynomial
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {K A I : Type} [Field K] [CommRing A] [Algebra K A]
    {D : Ample B} {f : B ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ B}
    {ev : A →ₐ[K] K} (P : Pointed D f o ev)

structure Cover (t : I → A) : Prop where
  sec : ∀ i, D.S (P.j (t i))
  nz : ∀ i, P.j (t i) ≠ 0
  all : ∀ x : B, x ∉ D.domain 1 → ∃ i, x ∈ D.domain (P.j (t i))

theorem smul {a : A} (ha : D.S (P.j a)) (c : K) (hc : c ≠ 0) (hn : P.j a ≠ 0) :
    D.S (P.j (c • a)) ∧ P.j (c • a) ≠ 0 ∧ D.domain (P.j a) ≤ D.domain (P.j (c • a)) := by
  rw [Algebra.smul_def,map_mul,P.scalar]
  have hn' : base f c ≠ 0 := (map_ne_zero (base f)).mpr hc
  refine ⟨fun x => ?_,mul_ne_zero hn' hn,fun x hx => ?_⟩
  · rw [mul_div_assoc]
    exact (loc x).mul_mem (base_at f _ _) (ha x)
  · change D.d x / (base f c * P.j a) ∈ loc x
    rw [div_mul_eq_div_div_swap,div_eq_mul_inv _ (base f c),← map_inv₀]
    exact (loc x).mul_mem hx (base_at f _ _)

theorem cover_tail [IsProper f] {t : Option I → A} (C : P.Cover t) {h : ℕ} (hh : h ≠ 0)
    (a : A) (ha : a ∈ P.L h) (c : ℕ → K) (hc : Function.Injective c) :
    ∀ᶠ l in atTop, let b := a + c l • (t none)^h
                   b ∈ P.L h ∧ P.j b ≠ 0 ∧ ∀ x : B, x ∉ D.domain 1 →
                     x ∈ (D.power h hh).domain (P.j b) ∨ ∃ i, x ∈ D.domain (P.j (t (some i))) := by
  let Z := ((D.domain 1 : Set B) ∪ ⋃ i, (D.domain (P.j (t (some i))) : Set B))ᶜ
  have hZ : IsClosed Z := ((D.domain 1).isOpen.union (isOpen_iUnion fun i =>
    (D.domain (P.j (t (some i)))).isOpen)).isClosed_compl
  have hi : Z ⊆ D.domain (P.j (t none)) := by
    intro x hx
    obtain ⟨i,hu⟩ := C.all x (fun hi => hx (Or.inl hi))
    cases i with
    | none => exact hu
    | some i => exact (hx (Or.inr (Set.mem_iUnion.mpr ⟨i,hu⟩))).elim
  have ht : t none ^ h ∈ P.L h := by
    change D.bounded h (P.j _)
    rw [map_pow]
    exact Ample.bounded.pow (C.sec none) h
  filter_upwards [D.perturb f hZ (C.sec none) (C.nz none) hi hh (a := P.j a) ha c hc] with l hl
  dsimp only
  refine ⟨(P.L h).add_mem ha ((P.L h).smul_mem _ ht),?_,?_⟩
  · rw [map_add,Algebra.smul_def,map_mul,P.scalar,map_pow]
    exact hl.1
  · intro x hx
    rw [map_add,Algebra.smul_def,map_mul,P.scalar,map_pow]
    by_cases hz : x ∈ Z
    · exact Or.inl (hl.2 hz)
    exact Or.inr (Set.mem_iUnion.mp ((not_not.mp hz).resolve_left hx))

end
end MO364658.Geo.Pointed

namespace MO364658.Geo.Pointed
open Filter TopologicalSpace Tube MvPolynomial
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {p : ℕ} [Fact p.Prime]
    {S I : Type} [CommRing S] [Algebra ℚ_[p] S]
    {D : Ample B} {f : B ⟶ Spec (.of ℚ_[p])} {o : Spec (.of ℚ_[p]) ⟶ B}
    {ev : S →ₐ[ℚ_[p]] ℚ_[p]} (P : Pointed D f o ev)
    {t : Option I → S} (C : P.Cover t) [Finite I] [IsProper f]

include C in
theorem weighted_extension {h : ℕ} (hh : h ≠ 0) (a : S) (ha : a ∈ P.L h) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, Nonempty (Projective.Extension f o ev
      (weighted p t (a + (p : S)^(l+1)*t none^h) h n)) := by
  let c := fun l : ℕ => (p : ℚ_[p])^(l+1)
  have hc : Function.Injective c := by
    intro m n he
    have h : p^(m+1) = p^(n+1) := Nat.cast_injective (R := ℚ_[p]) (by
      rw [Nat.cast_pow,Nat.cast_pow]; exact he)
    exact Nat.succ.inj ((pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective h)
  have h₁ : (D.power h hh).S 1 := by
    have ht := Ample.bounded.pow P.one h
    rw [one_pow] at ht
    exact ht
  have hU : (D.power h hh).domain 1 = D.domain 1 := by
    simpa only [one_pow] using D.domain_power hh P.one one_ne_zero
  have := D.domain_ne (a := 1) one_ne_zero
  filter_upwards [P.cover_tail C hh a ha c hc] with l hl
  have he : c l • t none^h = (p : S)^(l+1)*t none^h := by
    simp [Algebra.smul_def,c]
  dsimp only at hl
  rw [he] at hl
  let b := a + (p : S)^(l+1)*t none^h
  intro n
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hs (i : I) := P.smul (C.sec (some i)) _ (inv_ne_zero (pow_ne_zero n hp)) (C.nz _)
  let z (i : Option I) := i.elim (P.j b) (fun j => P.j (divide p n (t (some j))) ^ h)
  refine (D.power h hh).extension _ P.aff P.e ev _ P.origin h₁ hU ?_ z ?_ ?_ ?_ ?_
  · intro r
    rw [show Spec.preimage (P.aff.fromSpec ≫ f ≫ generic p) =
        CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]) ≫ Spec.preimage (P.aff.fromSpec ≫ f) by
          apply Spec.map_injective
          rw [Spec.map_preimage,Spec.map_comp,Spec.map_preimage,Category.assoc]]
    change P.e (weighted p t b h n (MvPolynomial.C r)) =
      Spec.preimage (P.aff.fromSpec ≫ f) (algebraMap ℤ_[p] ℚ_[p] r)
    rw [← P.scalars]
    simp [weighted,weights,unweighted,Tube.coeffs]
  · rintro (_|i) <;> change P.j (weighted p t b h n _) = _ <;>
      simp [z,weighted,weights,unweighted]
  · rintro (_|i)
    · exact hl.1
    · exact Ample.bounded.pow (hs i).1 h
  · rintro (_|i)
    · exact hl.2.1
    · exact pow_ne_zero _ (hs i).2.1
  · intro x hx
    rcases hl.2.2 x hx with hb|⟨i,hi⟩
    · exact ⟨none,hb⟩
    · refine ⟨some i,?_⟩
      change x ∈ (D.power h hh).domain (P.j (divide p n (t (some i))) ^ h)
      unfold divide
      rw [D.domain_power hh (hs i).1 (hs i).2.1]
      exact (hs i).2.2 hi

end
end MO364658.Geo.Pointed

namespace MO364658.Geo.Pointed
open Filter Curve Tube
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {p : ℕ} [Fact p.Prime]
    {S I : Type} [CommRing S] [Algebra ℚ_[p] S]
    {F : Type} [Field F] [Algebra ℚ_[p] F] {A H : Subalgebra ℚ_[p] F}
    {D : Ample B} {f : B ⟶ Spec (.of ℚ_[p])} {o : Spec (.of ℚ_[p]) ⟶ B}
    {ev : S →ₐ[ℚ_[p]] ℚ_[p]} (P : Pointed D f o ev)
    {t : Option I → S} (C : P.Cover t) [Finite I] [IsProper f]

include C in
theorem window_lifts [IsDedekindDomain A] [Algebra.FiniteType ℚ_[p] A]
    (π : S →ₐ[ℚ_[p]] A) (hs : Function.Surjective π)
    (v : A →ₐ[ℚ_[p]] ℚ_[p]) (ch : Charts H v (π (t none)))
    (hH : ∀ b ∈ H, ∃ n, ∃ x ∈ P.L n, (π x).val = b * (π (t none)).val ^ n) :
    WindowLifts t π H f o ev := by
  have : CompactSpace B := compactSpace_of_universallyClosed f
  let L (n : ℕ) := (P.L n).map π.toLinearMap
  have hmono : Monotone L := fun _ _ h => Submodule.map_mono (P.mono h)
  have hstep (n : ℕ) : ∀ x ∈ L n, π (t none)*x ∈ L (n+1) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,P.step (C.sec none) n x hx,map_mul π _ _⟩
  have hl (x : A) : ∃ n, x ∈ L n := by
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨n,hn⟩ := P.exhaust a
    exact ⟨n,a,hn,rfl⟩
  have hr (x : A) (q : ℕ) (hx : x ∈ window H (π (t none)) q) :
      ∃ n, π (t none) ^ n * x ∈ L (q+n) := by
    obtain ⟨n,a,ha,he⟩ := hH ((π (t none)).val⁻¹ ^ q * x.val) hx
    have hq : π a * π (t none)^q ∈ L (q+n) := by
      have hl' : ∀ k : ℕ, π a * π (t none)^k ∈ L (n+k) := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero,mul_one]; exact ⟨a,ha,rfl⟩
        | succ k ih =>
          rw [pow_succ,← mul_assoc,mul_comm _ (π (t none)),← Nat.add_assoc]
          exact hstep _ _ ih
      rw [Nat.add_comm]
      exact hl' q
    refine ⟨n,?_⟩
    have h : π a * π (t none)^q = π (t none)^n * x := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul,Subalgebra.coe_pow,he,Subalgebra.coe_mul,Subalgebra.coe_pow,
        inv_pow,mul_right_comm,mul_right_comm _ x.val,inv_mul_cancel₀ (pow_ne_zero _ ch.nz),
        one_mul,mul_comm]
    exact h ▸ hq
  filter_upwards [ch.lift_windows L hmono hstep hl hr,eventually_gt_atTop 0] with n hn hn'
  intro a ha
  obtain ⟨x,hx,he⟩ := hn ha
  exact ⟨x,he,P.weighted_extension C hn'.ne' x hx⟩

end
end MO364658.Geo.Pointed

namespace MO364658.Geo
variable {R F K : Type} [CommRing R] [Field F] [Field K]

theorem integral_by_val (i : R →+* F) (x : F)
    (h : ∀ V : ValuationSubring F, (∀ a, i a ∈ V) → x ∈ V) :
    i.IsIntegralElem x := by
  let := i.toAlgebra
  let T := (integralClosure R F).toSubring
  by_contra hx
  have hn : x ∉ T := hx
  have hi : IsIntegrallyClosedIn T F := by
    exact inferInstanceAs (IsIntegrallyClosedIn (integralClosure R F) F)
  obtain ⟨V,hV,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  exact hn (h V (fun a => hV ((integralClosure R F).algebraMap_mem a)))

theorem in_val (i : R →+* F) {x : F} (hx : i.IsIntegralElem x) (V : ValuationSubring F)
    (h : ∀ a, i a ∈ V) : x ∈ V := by
  have ht : IsIntegral V x := RingHom.IsIntegralElem.of_comp
    (f := i.codRestrict V.toSubring h) (g := algebraMap V F) hx
  obtain ⟨a,rfl⟩ := (isIntegrallyClosed_iff F).mp (inferInstanceAs (IsIntegrallyClosed V)) ht
  exact a.2

variable [Algebra K F]

theorem integral_both (a t : F)
    (h : IsIntegral (Algebra.adjoin K {t}) a) (h' : IsIntegral (Algebra.adjoin K {t⁻¹}) a) :
    IsIntegral K a := by
  apply integral_by_val
  intro V hv
  have hh : ∀ y : F, y ∈ V → IsIntegral (Algebra.adjoin K {y}) a → a ∈ V := by
    intro y hy ha
    apply in_val _ ha V
    intro z
    let U : Subalgebra K F := { V.toSubring with algebraMap_mem' := hv }
    have he : Algebra.adjoin K {y} ≤ U := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy)
    exact he z.2
  exact (V.mem_or_inv_mem t).elim (fun ht => hh t ht h) (fun ht => hh t⁻¹ ht h')

theorem constant_both {A : Subalgebra K F} (v : A →ₐ[K] K) (a : A) (t : F)
    (h : IsIntegral (Algebra.adjoin K {t}) a.val)
    (h' : IsIntegral (Algebra.adjoin K {t⁻¹}) a.val) (hz : v a = 0) :
    a = 0 := by
  have hi : IsIntegral K a := (isIntegral_algHom_iff A.val Subtype.val_injective).mp
    (integral_both a.val t h h')
  by_contra hn
  apply minpoly.coeff_zero_ne_zero hi hn
  have he := congrArg v (minpoly.aeval K a)
  rwa [← Polynomial.aeval_algHom_apply,hz,map_zero,Polynomial.coe_aeval_eq_eval,
    ← Polynomial.coeff_zero_eq_eval_zero] at he

end MO364658.Geo

namespace MO364658.Geo.Ample
variable {B : Scheme.{0}} [IsIntegral B] {K : Type} [Field K]
    (D : Ample B) (f : B ⟶ Spec (.of K)) [UniversallyClosed f]

theorem integral_chart {a : B.functionField} (ha : D.S a) (hn : a ≠ 0)
    {R : Type} [CommRing R] (i : R →+* B.functionField)
    (hk : ∀ c, base f c ∈ i.range)
    (hr : ∀ x : B, ∃ b : B.functionField, x ∈ D.domain b ∧ b/a ∈ i.range ∧ b ≠ 0)
    {u : B.functionField} (hu : u ∈ reg (D.domain a)) :
    i.IsIntegralElem u := by
  apply integral_by_val
  intro V hV
  have hs : i.range ≤ V.toSubring := by rintro _ ⟨z,rfl⟩; exact hV z
  obtain ⟨x,hx,hl⟩ := centre_exists f V (fun c => hs (hk c))
  obtain ⟨b,hb,he,hb'⟩ := hr x
  have hv : D.d x/a ∈ V.toSubring := mul_ratio hb' (hx hb) (hs he)
  have h : x ∈ D.domain a := by
    apply hl _ (div_ne_zero (D.nz x) hn) _ hv
    rw [inv_div]; exact ha x
  exact hx (mem_reg.mp hu x h)

end MO364658.Geo.Ample

namespace MO364658.Geo
open Filter
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {K S T I : Type} [Field K]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {D : Ample B} {f : B ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ B}
    {ev : S →ₐ[K] K} {P : Pointed D f o ev} {t : Option I → S}

structure Second (P : Pointed D f o ev) (t : Option I → S) (T : Type)
    [CommRing T] [Algebra K T] where
  j : T →+* B.functionField
  inj : Function.Injective j
  scalar : ∀ c : K, j (algebraMap K T c) = base f c
  mem : ∀ x, j x ∈ reg (D.domain (P.j (t none)))
  surj : ∀ y ∈ reg (D.domain (P.j (t none))), ∃ x, j x = y
  r : T
  ir : j r = (P.j (t none))⁻¹
  u : I → T
  iu : ∀ i, j (u i) = P.j (t (some i)) / P.j (t none)

namespace Pointed
variable (P : Pointed D f o ev) (C : P.Cover t)
include C

theorem integral [UniversallyClosed f] (x : S) :
    IsIntegral (Algebra.adjoin K (Set.range t)) x := by
  apply RingHom.IsIntegralElem.of_map P.inj
  apply D.integral_chart f P.one one_ne_zero _ _ _ (P.mem x)
  · intro c
    exact ⟨algebraMap _ _ c,P.scalar c⟩
  · intro y
    by_cases hy : y ∈ D.domain 1
    · exact ⟨1,hy,⟨1,by simp⟩,one_ne_zero⟩
    obtain ⟨i,hi⟩ := C.all y hy
    exact ⟨_,hi,⟨⟨t i,Algebra.subset_adjoin (Set.mem_range_self i)⟩,(div_one _).symm⟩,C.nz i⟩

end Pointed

namespace Second
variable (Q : Second P t T) (C : P.Cover t)
include C

theorem integral [UniversallyClosed f] (x : T) :
    IsIntegral (Algebra.adjoin K (insert Q.r (Set.range Q.u))) x := by
  apply RingHom.IsIntegralElem.of_map Q.inj
  refine D.integral_chart f (C.sec none) (C.nz none) _ ?_ ?_ (Q.mem x)
  · intro c
    exact ⟨algebraMap _ _ c,Q.scalar c⟩
  · intro y
    by_cases hy : y ∈ D.domain 1
    · exact ⟨1,hy,⟨⟨Q.r,Algebra.subset_adjoin (Set.mem_insert _ _)⟩,
        Q.ir.trans (one_div _).symm⟩,one_ne_zero⟩
    obtain ⟨i,hi⟩ := C.all y hy
    refine ⟨_,hi,?_,C.nz i⟩
    cases i with
    | none => exact ⟨1,by rw [map_one,div_self (C.nz none)]⟩
    | some i => exact ⟨⟨Q.u i,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩,
        Q.iu i⟩

theorem atLeft [CompactSpace B] (y : T) :
    ∃ n : ℕ, ∃ x ∈ P.L n, P.j x = Q.j y * P.j (t none)^n :=
  P.exhaust_other (C.sec none) (C.nz none) (Q.mem y)

theorem atRight [CompactSpace B] (x : S) :
    ∃ n : ℕ, ∃ y, Q.j y = P.j x * Q.j Q.r^n := by
  obtain ⟨n,hx⟩ := P.exhaust x
  refine ⟨n,Q.surj _ ?_⟩
  rw [Q.ir,inv_pow,← div_eq_mul_inv]
  exact D.restrict (C.sec none) (C.nz none) hx

end Second
end
end MO364658.Geo

namespace MO364658.Geo.Second
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] [CompactSpace B] {K S T I : Type} [Field K]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {D : Ample B} {f : B ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ B}
    {ev : S →ₐ[K] K} {P : Pointed D f o ev} {t : Option I → S}
    (Q : Second P t T) (C : P.Cover t) {F : Type} [Field F] [Algebra K F]
    (φ : S →ₐ[K] F) (ht : φ (t none) ≠ 0)
include C ht

theorem extend :
    ∃ ψ : T →ₐ[K] F, ∀ (y : T) (x : S) (n : ℕ), P.j x = Q.j y * P.j (t none)^n →
      φ x = ψ y * φ (t none)^n := by
  have h (y : T) : ∃ a : F, ∀ (x : S) (n : ℕ), P.j x = Q.j y * P.j (t none)^n →
      φ x = a * φ (t none)^n := by
    obtain ⟨m,z,_,hz⟩ := Q.atLeft C y
    refine ⟨φ z / φ (t none)^m,fun x n he => ?_⟩
    have e : x * t none ^ m = z * t none ^ n := P.inj (by
      rw [map_mul,map_pow,map_mul,map_pow,he,hz,mul_right_comm])
    rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ ht),← map_pow,← map_pow,
      ← map_mul,← map_mul,e]
  choose ψ hψ using h
  have hc (c : K) : ψ (algebraMap K T c) = algebraMap K F c := by
    have e := hψ (algebraMap K T c) (algebraMap K S c) 0
      (by rw [pow_zero,mul_one,P.scalar,Q.scalar])
    rw [pow_zero,mul_one,φ.commutes] at e
    exact e.symm
  have hmul (y z : T) : ψ (y*z) = ψ y * ψ z := by
    obtain ⟨m,u,_,hu⟩ := Q.atLeft C y
    obtain ⟨n,v,_,hv⟩ := Q.atLeft C z
    have e := hψ (y*z) (u*v) (m+n) (by
      rw [map_mul,hu,hv,map_mul,pow_add,mul_mul_mul_comm])
    apply mul_right_cancel₀ (pow_ne_zero (m+n) ht)
    rw [← e,map_mul,hψ y u m hu,hψ z v n hv,pow_add,mul_mul_mul_comm]
  have hadd (y z : T) : ψ (y+z) = ψ y + ψ z := by
    obtain ⟨m,u,_,hu⟩ := Q.atLeft C y
    obtain ⟨n,v,_,hv⟩ := Q.atLeft C z
    have e := hψ (y+z) (u*t none^n+v*t none^m) (m+n) (by
      rw [map_add,map_mul,map_mul,hu,hv,map_pow,map_pow,map_add,pow_add,add_mul,
        mul_assoc,mul_assoc,mul_comm (P.j (t none)^n)])
    apply mul_right_cancel₀ (pow_ne_zero (m+n) ht)
    rw [← e,map_add,map_mul,map_mul,hψ y u m hu,hψ z v n hv,map_pow,map_pow,pow_add,
      add_mul,mul_assoc,mul_assoc,mul_comm (φ (t none)^n)]
  exact ⟨{ toFun := ψ
           map_zero' := by simpa using hc 0
           map_one' := by simpa using hc 1
           map_mul' := hmul
           map_add' := hadd
           commutes' := hc },hψ⟩

omit ht in
theorem clear_ideal (x : S) (hx : x ∈ Ideal.span (Set.range fun i => t (some i))) :
    ∃ n : ℕ, ∃ y ∈ Ideal.span (Set.range Q.u), Q.j y = P.j x * Q.j Q.r ^ n := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0,0,Ideal.zero_mem _,by simp⟩
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨1,Q.u i,Ideal.subset_span (Set.mem_range_self i),by
      rw [Q.iu,Q.ir,pow_one,div_eq_mul_inv]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,a,ha,he⟩ := hx
    obtain ⟨n,b,hb,hg⟩ := hy
    exact ⟨m+n,a*Q.r^n+b*Q.r^m,Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha)
      (Ideal.mul_mem_right _ _ hb),by
      rw [map_add,map_mul,map_mul,he,hg,map_add,map_pow,map_pow,pow_add,add_mul,
        mul_assoc,mul_assoc,mul_comm (Q.j Q.r^n)]⟩
  | smul b x _ hx =>
    obtain ⟨m,a,ha,he⟩ := hx
    obtain ⟨n,y,hy⟩ := Q.atRight C b
    exact ⟨n+m,y*a,Ideal.mul_mem_left _ _ ha,by
      rw [smul_eq_mul,map_mul,hy,he,map_mul,pow_add,mul_mul_mul_comm]⟩

theorem opposite (hk : RingHom.ker φ = Ideal.span (Set.range fun i => t (some i)))
    (hr : ∀ y : T, Q.r*y ∈ Ideal.span (Set.range Q.u) → y ∈ Ideal.span (Set.range Q.u)) :
    ∃ ψ : T →ₐ[K] F, RingHom.ker ψ = Ideal.span (Set.range Q.u) ∧
      ψ Q.r = (φ (t none))⁻¹ ∧
      ∀ (y : T) (x : S) (n : ℕ), P.j x = Q.j y * P.j (t none)^n →
        φ x = ψ y * φ (t none)^n := by
  obtain ⟨ψ,hψ⟩ := Q.extend C φ ht
  refine ⟨ψ,le_antisymm ?_ (Ideal.span_le.mpr ?_),?_,hψ⟩
  · intro y hy
    obtain ⟨n,x,_,he⟩ := Q.atLeft C y
    have hx : x ∈ RingHom.ker φ := RingHom.mem_ker.mpr (by
      rw [hψ _ _ _ he,RingHom.mem_ker.mp hy,zero_mul])
    obtain ⟨m,z,hz,hm⟩ := Q.clear_ideal C x (hk.le hx)
    have h : Q.r^m * y = Q.r^n * z := by
      apply Q.inj
      rw [map_mul,map_mul,map_pow,map_pow,hm,he,Q.ir,inv_pow,inv_pow]
      field_simp [C.nz none]
    have h' : Q.r^m * y ∈ Ideal.span (Set.range Q.u) := h ▸ Ideal.mul_mem_left _ _ hz
    clear h hm
    induction m with
    | zero => simpa using h'
    | succ m ih =>
      apply ih
      apply hr
      rwa [pow_succ',mul_assoc] at h'
  · rintro _ ⟨i,rfl⟩
    have he := hψ (Q.u i) (t (some i)) 1 (by rw [Q.iu,pow_one,div_mul_cancel₀ _ (C.nz none)])
    have h0 : φ (t (some i)) = 0 := RingHom.mem_ker.mp
      (hk.ge (Ideal.subset_span (Set.mem_range_self i)))
    rw [h0,pow_one] at he
    exact RingHom.mem_ker.mpr ((mul_eq_zero.mp he.symm).resolve_right ht)
  · have he := hψ Q.r 1 1 (by rw [Q.ir,pow_one,map_one,inv_mul_cancel₀ (C.nz none)])
    rw [map_one,pow_one] at he
    exact eq_inv_of_mul_eq_one_left he.symm

end
end MO364658.Geo.Second

namespace MO364658.Geo
variable {K F S : Type} [Field K] [Field F] [Algebra K F] [CommRing S] [Algebra K S]

theorem map_integral (φ : S →ₐ[K] F) (s : Set S) (t : F)
    (ht : ∀ x ∈ s, φ x ∈ Algebra.adjoin K {t}) (x : S) (hx : IsIntegral (Algebra.adjoin K s) x) :
    IsIntegral (Algebra.adjoin K {t}) (φ x) := by
  let A := Algebra.adjoin K {t}
  have hle : Algebra.adjoin K s ≤ A.comap φ := Algebra.adjoin_le ht
  let i : Algebra.adjoin K s →+* A := (φ.toRingHom.comp (Algebra.adjoin K s).val.toRingHom).codRestrict
    A.toSubring (fun z => hle z.2)
  exact RingHom.IsIntegralElem.of_comp (f := i) (g := algebraMap A F)
    (RingHom.IsIntegralElem.map hx φ.toRingHom)

theorem curve_dedekind {A : Subalgebra K F} [Algebra.FiniteType K A] [IsIntegrallyClosed A]
    (t : A) (hi : ∀ x : A, IsIntegral (Algebra.adjoin K {t.val}) x.val) :
    IsDedekindDomain A := by
  let f := (Polynomial.aeval t (R := K)).toRingHom
  let := f.toAlgebra
  have he : Algebra.IsIntegral (Polynomial K) A := by
    constructor
    intro x
    apply RingHom.IsIntegralElem.of_map (g := A.val.toRingHom) Subtype.val_injective
    apply integral_by_val
    intro V hv
    apply in_val _ (hi x) V
    intro a
    obtain ⟨P,hP⟩ := Algebra.adjoin_mem_exists_aeval K t.val a.2
    have hw : Polynomial.aeval t.val P = (f P).val := Polynomial.aeval_algHom_apply A.val _ _
    change a.val ∈ V
    rw [← hP,hw]
    exact hv P
  have := Ring.DimensionLEOne.of_isIntegral (Polynomial K) A
  have := Algebra.FiniteType.isNoetherianRing K A
  have : IsDedekindRing A := { toIsNoetherian := inferInstance, toDimensionLEOne := inferInstance, toIsIntegralClosure := inferInstance }
  exact ⟨⟩

theorem image_normal (φ : S →ₐ[K] F) {I : Ideal S} (hk : RingHom.ker φ = I)
    [IsIntegrallyClosed (S ⧸ I)] : IsIntegrallyClosed φ.range := by
  subst I
  exact IsIntegrallyClosed.of_equiv (Ideal.quotientKerEquivRange φ).toRingEquiv

end MO364658.Geo

namespace MO364658.Geo.Second
open Curve
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] [CompactSpace B] {K S T I : Type} [Field K]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {D : Ample B} {f : B ⟶ Spec (.of K)} [UniversallyClosed f] {o : Spec (.of K) ⟶ B}
    {ev : S →ₐ[K] K} {P : Pointed D f o ev} {t : Option I → S}
    (Q : Second P t T) (C : P.Cover t) {F : Type} [Field F] [Algebra K F]
    {A : Subalgebra K F} (π : S →ₐ[K] A) (v : A →ₐ[K] K)
    (hv : v.comp π = ev) (hs : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span (Set.range fun i => t (some i)))
    (ht : ev (t none) = 0) (hd : π (t none) ∉ RingHom.ker v ^ 2)

include Q C hv hs hk ht hd in
theorem charts (hr : ∀ y : T, Q.r*y ∈ Ideal.span (Set.range Q.u) → y ∈ Ideal.span (Set.range Q.u))
    [IsIntegrallyClosed (T ⧸ Ideal.span (Set.range Q.u))] :
    ∃ H : Subalgebra K F, IsIntegrallyClosed H ∧ Charts H v (π (t none)) ∧
      ∀ b ∈ H, ∃ n, ∃ x ∈ P.L n, (π x).val = b * (π (t none)).val ^ n := by
  let φ := A.val.comp π
  have he : RingHom.ker φ = Ideal.span (Set.range fun i => t (some i)) := by
    rw [← hk]
    ext x
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val (RingHom.mem_ker.mp h)⟩
  have hn : φ (t none) ≠ 0 := fun h => hd (by rw [show π (t none) = 0 from Subtype.ext h]; exact Ideal.zero_mem _)
  obtain ⟨ψ,hψ,hi,hw⟩ := Q.opposite C φ hn he hr
  have pos (x : A) : IsIntegral (Algebra.adjoin K {(π (t none)).val}) x.val := by
    obtain ⟨z,rfl⟩ := hs x
    refine map_integral φ (Set.range t) _ ?_ z (P.integral C z)
    rintro _ ⟨(_|i),rfl⟩
    · exact Algebra.subset_adjoin rfl
    · rw [RingHom.mem_ker.mp (he.ge (Ideal.subset_span (Set.mem_range_self i)))]
      exact Subalgebra.zero_mem _
  have neg (x : T) : IsIntegral (Algebra.adjoin K {(π (t none)).val⁻¹}) (ψ x) := by
    refine map_integral ψ _ _ ?_ x (Q.integral C x)
    rintro _ (rfl|⟨i,rfl⟩)
    · rw [hi]
      exact Algebra.subset_adjoin rfl
    · rw [RingHom.mem_ker.mp (hψ.ge (Ideal.subset_span (Set.mem_range_self i)))]
      exact Subalgebra.zero_mem _
  have hz : v (π (t none)) = 0 := by rw [← AlgHom.comp_apply,hv,ht]
  refine ⟨ψ.range,image_normal ψ hψ,⟨hz,hd,⟨Q.r,hi⟩,?_,?_,pos⟩,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := hs x
    obtain ⟨n,y,hy⟩ := Q.atRight C z
    have he' : P.j z = Q.j y * P.j (t none)^n := by
      rw [hy,Q.ir,inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (C.nz none)),mul_one]
    refine ⟨n,y,?_⟩
    change ψ y = (φ (t none))⁻¹^n * φ z
    rw [hw _ _ _ he',inv_pow,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ hn),mul_one]
  · rintro x ⟨y,hy⟩ h
    apply constant_both v x (π (t none)).val (pos x) _ h
    rw [← hy]; exact neg y
  · rintro _ ⟨y,rfl⟩
    obtain ⟨n,x,hx,e⟩ := Q.atLeft C y
    exact ⟨n,x,hx,hw _ _ _ e⟩

end
end MO364658.Geo.Second

namespace MO364658.Geo
open Tube MvPolynomial
variable {K S I : Type} [Field K] [CommRing S] [Algebra K S]

theorem lift_fraction (J : Ideal S) [IsDomain (S ⧸ J)] (ev : S →ₐ[K] K) (he : J ≤ RingHom.ker ev) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (A : Subalgebra K F) (π : S →ₐ[K] A)
      (v : A →ₐ[K] K), Function.Surjective π ∧ RingHom.ker π = J ∧ v.comp π = ev ∧ IsFractionRing A F := by
  let F := FractionRing (S ⧸ J)
  let u : (S ⧸ J) →ₐ[K] F := IsScalarTower.toAlgHom K _ _
  let A := u.range
  let e := AlgEquiv.ofInjective u (IsFractionRing.injective _ _)
  let π := e.toAlgHom.comp (Ideal.Quotient.mkₐ K J)
  let v := (Ideal.Quotient.liftₐ J ev (fun a ha => he ha)).comp e.symm.toAlgHom
  refine ⟨F,inferInstance,inferInstance,A,π,v,e.surjective.comp Ideal.Quotient.mk_surjective,?_,?_,?_⟩
  · ext x
    change e (Ideal.Quotient.mk J x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
  · ext x
    simp [v,π]
    rfl
  · apply IsFractionRing.of_field
    intro z
    obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective (S ⧸ J) z
    exact ⟨e a,e b,h.symm⟩

theorem param_simple {A : Type} [CommRing A] [Algebra K A] (v : A →ₐ[K] K) (a : A)
    (h : Parameters v.toRingHom (fun _ : Unit => a)) :
    a ∉ RingHom.ker v ^ 2 := by
  intro ha
  have he : X () ∈ idealOfVars Unit K ^ 2 := h 2 _ (by rw [eval₂Hom_X']; exact ha)
  have hs := (mem_pow_idealOfVars_iff' _ _).mp he (Finsupp.single () 1) (by simp)
  simp at hs

end MO364658.Geo

namespace MO364658.Geo
open Tube Curve MvPolynomial
variable {B : Scheme.{0}} [IsIntegral B] {p : ℕ} [Fact p.Prime]
    {S T I : Type} [CommRing S] [Algebra ℚ_[p] S] [CommRing T] [Algebra ℚ_[p] T]
    {D : Ample B} {f : B ⟶ Spec (.of ℚ_[p])} {o : Spec (.of ℚ_[p]) ⟶ B}
    {ev : S →ₐ[ℚ_[p]] ℚ_[p]} (P : Pointed D f o ev)
    {t : Option I → S} (C : P.Cover t) (Q : Second P t T)
    [Finite I] [IsProper f] [Smooth f] [GeometricallyIntegral f]
    [IsDomain S] [Algebra.FiniteType ℚ_[p] S]

include C in
set_option maxHeartbeats 1200000 in
theorem model_of_slice (hfo : o ≫ f = 𝟙 _)
    (ht : ∀ i, ev (t i) = 0)
    (hpar : Parameters ev.toRingHom t)
    (ha : ∀ x : S, approx (eval₂Hom (algebraMap ℚ_[p] S) t) (RingHom.ker ev ^ 2) x)
    [IsDomain (S ⧸ Ideal.span (Set.range (fun i => t (some i))))]
    [IsIntegrallyClosed (S ⧸ Ideal.span (Set.range (fun i => t (some i))))]
    [IsIntegrallyClosed (T ⧸ Ideal.span (Set.range Q.u))]
    (hr : ∀ y : T, Q.r*y ∈ Ideal.span (Set.range Q.u) → y ∈ Ideal.span (Set.range Q.u)) :
    HasModel f o := by
  have : CompactSpace B := compactSpace_of_universallyClosed f
  let J := Ideal.span (Set.range fun i => t (some i))
  have hle : J ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ht _
  obtain ⟨F,hF,hKF,A,π,v,hs,hk,hv,hAF⟩ := lift_fraction J ev hle
  have : IsIntegrallyClosed A :=
    IsIntegrallyClosed.of_equiv ((Ideal.quotientEquivAlgOfEq ℚ_[p] hk.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hs)).toRingEquiv
  have : Algebra.FiniteType ℚ_[p] A := .of_surjective π hs
  have hd := param_simple v _ (hpar.curve ha π hs hk.le v hv)
  obtain ⟨H,hH,ch,hH'⟩ := Q.charts C π v hv hs hk (ht none) hd hr
  have := curve_dedekind (π (t none)) ch.integral
  exact model_charts t π hfo hs hk ev ht hpar ha v hv ch (P.window_lifts C π hs v ch hH')

end MO364658.Geo

namespace MO364658.Cut
open Filter MvPolynomial Topology
variable {K I : Type} [NontriviallyNormedField K]

theorem avoid_poly {P : MvPolynomial I K} (h : P ≠ 0) :
    ∀ᶠ c in residual (I → K), eval c P ≠ 0 := by
  apply residual_of_dense_open (isOpen_ne_fun (continuous_eval P) continuous_const)
  rw [dense_iff_inter_open]
  intro U hU hu
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ : ∃ y, eval y P ≠ 0 := by
    by_contra! he
    exact h (MvPolynomial.funext fun z => (he z).trans (map_zero _).symm)
  let f (t : K) := fun i => x i + t * (y i - x i)
  let w := eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) +
    Polynomial.X * Polynomial.C (y i - x i))
  have he (t : K) : Polynomial.eval t (w P) = eval (f t) P := by
    have hw : (Polynomial.evalRingHom t).comp w = eval (f t) := by
      ext <;> simp [w, f]
    exact RingHom.congr_fun hw P
  have hn : w P ≠ 0 := by
    intro hw
    have hp := he 1
    rw [hw,Polynomial.eval_zero,show f 1 = y by ext; simp [f]] at hp
    exact hy hp.symm
  have ht : Continuous f := by unfold f; fun_prop
  have hh : f ⁻¹' U ∈ 𝓝 (0 : K) :=
    (ht.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [f] using hx)))
  have hi : (f ⁻¹' U).Infinite := infinite_of_mem_nhds _ hh
  obtain ⟨t,ht,ht'⟩ := hi.exists_notMem_finite (Polynomial.finite_setOfPred_isRoot hn)
  exact ⟨f t,ht,fun hc => ht' ((he t).trans hc)⟩

end MO364658.Cut

namespace MO364658.Cut
open Filter MvPolynomial
variable {K I T V W J : Type} [NontriviallyNormedField K]
    [AddCommGroup V] [Module (MvPolynomial I K) V] [AddCommGroup W] [Module K W]
    (φ : (I → K) → V →+ W)
    (hφ : ∀ c a v, φ c (a • v) = eval c a • φ c v)
    (Z : (I → K) → Submodule K W)
    (L : T → V →ₗ[MvPolynomial I K] MvPolynomial I K)

include hφ in
set_option maxHeartbeats 800000 in
theorem specialize
    (h : ∀ v, (∀ t, L t v = 0) → ∀ᶠ c in residual (I → K), φ c v ∈ Z c)
    (s : Finset J) (a : J → V) :
    ∀ᶠ c in residual (I → K), ∀ f : J → K,
      (∀ t, ∑ j ∈ s, f j * eval c (L t (a j)) = 0) →
        ∑ j ∈ s, f j • φ c (a j) ∈ Z c := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hh : ∀ i ∈ s, ∀ t, L t (a i) = 0
    · filter_upwards [eventually_finset_ball.mpr fun i hi => h (a i) (hh i hi)] with c hc f _
      exact Submodule.sum_mem _ fun i hi => (Z c).smul_mem _ (hc i hi)
    push Not at hh
    obtain ⟨i,hi,t,ht⟩ := hh
    let b j := L t (a i) • a j - L t (a j) • a i
    have hb : b i = 0 := sub_self _
    filter_upwards [ih (s.erase i) (Finset.erase_ssubset hi) b,avoid_poly ht] with c hc hn f hf
    have h' : ∀ u, ∑ j ∈ s.erase i, f j * eval c (L u (b j)) = 0 := by
      intro u
      rw [Finset.sum_erase_eq_sub hi,hb,map_zero,map_zero,mul_zero,sub_zero]
      calc
        _ = eval c (L t (a i)) * (∑ j ∈ s, f j * eval c (L u (a j))) -
            (∑ j ∈ s, f j * eval c (L t (a j))) * eval c (L u (a i)) := by
          rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          simp only [b,map_sub,map_smul,smul_eq_mul,map_mul]
          ring
        _ = 0 := by rw [hf u,hf t,mul_zero,zero_mul,sub_zero]
    have hw := hc f h'
    rw [Finset.sum_erase_eq_sub hi,hb,map_zero,smul_zero,sub_zero] at hw
    have he : ∑ j ∈ s, f j • φ c (b j) =
        eval c (L t (a i)) • (∑ j ∈ s, f j • φ c (a j)) -
          (∑ j ∈ s, f j * eval c (L t (a j))) • φ c (a i) := by
      rw [Finset.smul_sum,Finset.sum_smul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [b,map_sub,hφ,smul_sub,smul_smul,mul_comm (f j)]
    rw [he,hf t,zero_smul,sub_zero] at hw
    exact ((Z c).smul_mem_iff hn).mp hw

end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial Filter
noncomputable section
variable {K I J S T : Type} [NontriviallyNormedField K] [CommRing S] [Algebra K S]

def sp (c : I → K) : MvPolynomial I S →+* S :=
  eval (algebraMap K S ∘ c)

theorem sp_X (c : I → K) (i : I) :
    sp (S := S) c (X i) = algebraMap K S (c i) := eval_X _

theorem sp_C (c : I → K) (a : S) : sp c (C a) = a := eval_C _

theorem sp_map (c : I → K) (p : MvPolynomial I K) :
    sp c (MvPolynomial.map (algebraMap K S) p) = algebraMap K S (eval c p) := by
  have he : (sp c).comp (MvPolynomial.map (algebraMap K S)) =
      (algebraMap K S).comp (eval c) := by
    ext <;> simp [sp]
  exact RingHom.congr_fun he p

def Regular (x : (I → K) → S) := ∃ p : MvPolynomial I S, ∀ c, sp c p = x c

theorem Regular.const (x : S) : Regular (fun _ : I → K => x) := ⟨C x,fun _ => sp_C _ _⟩

theorem Regular.add {x y : (I → K) → S} (h : Regular x) (h' : Regular y) :
    Regular (fun c => x c + y c) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p+q,fun c => by rw [map_add,hp,hq]⟩

theorem Regular.mul {x y : (I → K) → S} (h : Regular x) (h' : Regular y) :
    Regular (fun c => x c * y c) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p*q,fun c => by rw [map_mul,hp,hq]⟩

theorem Regular.sub {x y : (I → K) → S} (h : Regular x) (h' : Regular y) :
    Regular (fun c => x c - y c) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p-q,fun c => by rw [map_sub,hp,hq]⟩

theorem Regular.smul (p : MvPolynomial I K) (a : S) :
    Regular (fun c => eval c p • a) :=
  ⟨MvPolynomial.map (algebraMap K S) p * C a,fun c => by simp only [map_mul,sp_map,sp_C,Algebra.smul_def]⟩

theorem Regular.sum (s : Finset J) {x : J → (I → K) → S} (h : ∀ j, Regular (x j)) :
    Regular (fun c => ∑ j ∈ s, x j c) := by
  choose p hp using h
  exact ⟨∑ j ∈ s, p j,fun c => by rw [map_sum]; simp only [hp]⟩

theorem Regular.linear {x : (I → K) → S} (h : Regular x)
    {B : Type} [CommRing B] [Algebra K B] (L : S →ₗ[K] B) : Regular (fun c => L (x c)) := by
  obtain ⟨p,hp⟩ := h
  simp_rw [← hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp only [sp_C]; exact .const _
  | add p q h g => simp only [map_add]; exact h.add g
  | mul_X p i h =>
    obtain ⟨q,hq⟩ := h
    refine ⟨q * X i,fun c => ?_⟩
    simp only [map_mul,sp_X,hq]
    rw [mul_comm,mul_comm (sp c p),← Algebra.smul_def,
      ← Algebra.smul_def,map_smul]

theorem sp_self (c : I → K) : sp (S := K) c = eval c := by
  ext <;> simp [sp]

theorem Regular.eq_zero {x : (I → K) → S} (h : Regular x) (hx : ∀ c, x c = 0) :
    ∀ y : I → S, ∀ p : MvPolynomial I S, (∀ c, sp c p = x c) → eval y p = 0 := by
  intro y p hp
  classical
  have he : p = 0 := by
    ext m
    by_contra hn
    rw [coeff_zero] at hn
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K hn
    let q := ∑ v ∈ p.support, monomial v (l (coeff v p))
    have hw (c : I → K) : eval c q = l (sp c p) := by
      conv => rhs; rw [p.as_sum]
      simp only [q,map_sum,monomial_eq,Finsupp.prod,map_mul,map_prod,map_pow,eval_C,eval_X,sp_C,sp_X]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← map_pow, ← map_prod]
      rw [mul_comm, mul_comm (coeff i p),← Algebra.smul_def,map_smul]
      rfl
    have hq : q = 0 := MvPolynomial.funext fun c => by rw [hw,hp,hx,map_zero,map_zero]
    have hz := congrArg (coeff m) hq
    simp [q,coeff_sum,MvPolynomial.coeff_monomial,mem_support_iff.mpr hn] at hz
    exact hl hz
  rw [he,map_zero]

theorem countable_span (K S : Type) [Field K] [CommRing S] [Algebra K S] [Algebra.FiniteType K S] :
    ∃ (J : Type) (_ : Countable J) (a : J → S), ∀ x : S,
      ∃ (s : Finset J) (f : J → K), ∑ i ∈ s, f i • a i = x := by
  obtain ⟨n,u,hu⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K S)
  let b := MvPolynomial.basisMonomials (Fin n) K
  refine ⟨_,inferInstance,fun i => u (b i),?_⟩
  intro x
  obtain ⟨P,rfl⟩ := hu x
  refine ⟨(b.repr P).support,b.repr P,?_⟩
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul] using
    congrArg u (b.linearCombination_repr P)

end
end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial Filter
variable {K I J W T : Type} [NontriviallyNormedField K]
    [AddCommGroup W] [Module K W]

def SpanCountable (K W : Type) [Field K] [AddCommGroup W] [Module K W] :=
  ∃ (J : Type) (_ : Countable J) (a : J → W), ∀ x : W,
    ∃ (s : Finset J) (f : J → K), ∑ i ∈ s, f i • a i = x

set_option maxHeartbeats 1000000 in
theorem general_kernel
    (hW : SpanCountable K W)
    (L : T → (I → K) → W →ₗ[K] K)
    (hL : ∀ t x, Regular (fun c => L t c x))
    (Z : (I → K) → Submodule K W)
    (h : ∀ {J : Type} (s : Finset J) (f : J → MvPolynomial I K) (a : J → W),
      (∀ t c, L t c (∑ j ∈ s, eval c (f j) • a j) = 0) →
      ∀ c, ∑ j ∈ s, eval c (f j) • a j ∈ Z c) :
    ∀ᶠ c in residual (I → K), ∀ x : W, (∀ t, L t c x = 0) → x ∈ Z c := by
  classical
  obtain ⟨J,_,a,ha⟩ := hW
  choose P hP using hL
  simp_rw [sp_self] at hP
  have aux (s : Finset J) : ∀ᶠ c in residual (I → K), ∀ f : J → K,
      (∀ t, L t c (∑ j ∈ s, f j • a j) = 0) → ∑ j ∈ s, f j • a j ∈ Z c := by
    let φ (c : I → K) : (J → MvPolynomial I K) →+ W := {
      toFun := fun v => ∑ j ∈ s, eval c (v j) • a j
      map_zero' := by simp
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib] }
    have hm (c : I → K) (p : MvPolynomial I K) (v : (J → MvPolynomial I K)) :
        φ c (p • v) = eval c p • φ c v := by
      simp [φ,Pi.smul_apply,Finset.smul_sum,smul_smul]
    let Y (t : T) : (J → MvPolynomial I K) →ₗ[MvPolynomial I K] MvPolynomial I K := {
      toFun := fun v => ∑ j ∈ s, v j * P t (a j)
      map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum,mul_assoc] }
    have hy (t : T) (c : I → K) (v : (J → MvPolynomial I K)) : eval c (Y t v) = L t c (φ c v) := by
      simp [φ,Y,map_sum,map_smul,hP]
    let b (j : J) : (J → MvPolynomial I K) := Pi.single j 1
    have hb (c : I → K) (j : J) (hj : j ∈ s) : φ c (b j) = a j := by
      change ∑ k ∈ s, eval c (b j k) • a k = _
      rw [Finset.sum_eq_single_of_mem j hj]
      · simp [b]
      · intro k _ hk; simp [b,Pi.single_eq_of_ne hk]
    have he (c : I → K) (f : J → K) :
        ∑ j ∈ s, f j • φ c (b j) = ∑ j ∈ s, f j • a j :=
      Finset.sum_congr rfl fun j hj => by rw [hb c j hj]
    have hz (v : (J → MvPolynomial I K)) (hv : ∀ t, Y t v = 0) : ∀ᶠ c in residual (I → K), φ c v ∈ Z c := by
      apply Eventually.of_forall
      exact h s v a fun t c => (hy t c v).symm.trans (by rw [hv,map_zero])
    filter_upwards [specialize φ hm Z Y hz s b] with c hc f hf
    rw [← he]
    refine hc f fun t => ?_
    rw [← he c f] at hf
    simpa only [map_sum,map_smul,smul_eq_mul,hy] using hf t
  filter_upwards [eventually_countable_forall.mpr aux] with c hc x hx
  obtain ⟨s,f,rfl⟩ := ha x
  exact hc s f hx

end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial
noncomputable section
variable {K S I : Type} [Field K] [CommRing S] [Algebra K S]
    (v : S →ₐ[K] K) (D : Derivation K S S)

def jet (n : ℕ) : S →ₗ[K] K :=
  v.toLinearMap.comp (D.toLinearMap ^ n)

theorem jet_zero (x : S) : jet v D 0 x = v x := rfl

theorem jet_succ (n : ℕ) (x : S) : jet v D (n+1) x = jet v D n (D x) := by
  unfold jet
  rw [pow_succ]
  rfl

def Lead (x : S) (n : ℕ) (a : K) : Prop :=
  (∀ i < n, jet v D i x = 0) ∧ jet v D n x = n.factorial * a

variable {v D} {x y : S} {n m : ℕ} {a b : K}

theorem lead_zero (v : S →ₐ[K] K) (D : Derivation K S S) (x : S) :
    Lead v D x 0 (v x) := ⟨by simp,by simp [jet_zero]⟩

theorem Lead.lower (h : Lead v D x n a) (hl : m < n) : Lead v D x m 0 :=
  ⟨fun i hi => h.1 _ (hi.trans hl),by rw [h.1 _ hl,mul_zero]⟩

theorem lead_succ : Lead v D x (n+1) a ↔ v x = 0 ∧ Lead v D (D x) n ((n+1 : K) * a) := by
  have e : ((n+1).factorial : K) * a = n.factorial * ((n+1 : K) * a) := by
    rw [Nat.factorial_succ]; push_cast; ring
  constructor
  · intro h
    exact ⟨h.1 0 (Nat.succ_pos _),fun i hi => by rw [← jet_succ]; exact h.1 _ (by omega),
      by rw [← jet_succ,h.2,e]⟩
  · rintro ⟨h,g⟩
    refine ⟨?_,by rw [jet_succ,g.2,e]⟩
    rintro (_|i) hi
    · exact h
    · rw [jet_succ]; exact g.1 _ (by omega)

theorem Lead.add (h : Lead v D x n a) (g : Lead v D y n b) :
    Lead v D (x+y) n (a+b) :=
  ⟨fun i hi => by rw [map_add,h.1 i hi,g.1 i hi,add_zero],
    by rw [map_add,h.2,g.2,mul_add]⟩

theorem Lead.mul (h : Lead v D x n a) (g : Lead v D y m b) :
    Lead v D (x*y) (n+m) (a*b) := by
  induction n generalizing x a y m b with
  | zero =>
    have hx : v x = a := by simpa [jet_zero] using h.2
    clear h
    rw [zero_add]
    induction m generalizing x a y b with
    | zero =>
      have hy : v y = b := by simpa [jet_zero] using g.2
      simpa only [map_mul,hx,hy] using lead_zero v D (x*y)
    | succ m ih =>
      obtain ⟨hy,g'⟩ := lead_succ.mp g
      rw [lead_succ,map_mul,hy,mul_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
      refine ⟨rfl,?_⟩
      have h1 := ih g' hx
      have h2 := ih (g.lower (Nat.lt_succ_self m)) (rfl : v (D x) = _)
      convert (h1.add h2) using 1
      all_goals first | rfl | ring
  | succ n ih =>
    obtain ⟨hx,h'⟩ := lead_succ.mp h
    induction m generalizing y b with
    | zero =>
      have hy : v y = b := by simpa [jet_zero] using g.2
      rw [add_zero,lead_succ,map_mul,hx,zero_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
      refine ⟨rfl,?_⟩
      have h1 := ih (h.lower (Nat.lt_succ_self n)) (lead_zero v D (D y))
      have h2 := ih h' g
      convert (h1.add h2) using 1
      all_goals first | rfl | ring
    | succ m ih' =>
      obtain ⟨hy,g'⟩ := lead_succ.mp g
      rw [Nat.add_succ,lead_succ,map_mul,hx,zero_mul,Derivation.leibniz,smul_eq_mul,
        smul_eq_mul,mul_comm y]
      refine ⟨rfl,?_⟩
      have h1 := ih' g'
      have h2 := ih h' g
      rw [show n+(m+1) = n+1+m by omega] at h2
      convert (h1.add h2) using 1
      all_goals try push_cast
      all_goals first | rfl | ring

variable [CharZero K]

theorem Lead.unique (h : Lead v D x n a) (g : Lead v D x n b) : a = b :=
  mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n) (h.2.symm.trans g.2)

theorem exists_lead (h : ¬ ∀ i, jet v D i x = 0) :
    ∃ n, ∃ a ≠ 0, Lead v D x n a := by
  classical
  push Not at h
  let n := Nat.find h
  have hn : jet v D n x ≠ 0 := Nat.find_spec h
  have hf : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact ⟨n,_,div_ne_zero hn hf,fun i hi => not_not.mp (Nat.find_min h hi),
    (mul_div_cancel₀ _ hf).symm⟩

theorem prime_jet (h : ∀ i, jet v D i (x*y) = 0) :
    (∀ i, jet v D i x = 0) ∨ ∀ i, jet v D i y = 0 := by
  by_contra! hn
  obtain ⟨n,a,ha,hx⟩ := exists_lead (v := v) (D := D) (x := x) (by push Not; exact hn.1)
  obtain ⟨m,b,hb,hy⟩ := exists_lead (v := v) (D := D) (x := y) (by push Not; exact hn.2)
  exact mul_ne_zero ha hb ((hx.mul hy).unique ⟨fun i _ => h i,by rw [h,mul_zero]⟩)

end
end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial
noncomputable section
variable {K S I : Type} [Field K] [CommRing S] [Algebra K S]
    {v : S →ₐ[K] K} {D : Derivation K S S}

theorem Lead.power {x : S} {a : K} (h : Lead v D x 1 a) (n : ℕ) :
    Lead v D (x^n) n (a^n) := by
  induction n with
  | zero => simpa using lead_zero v D 1
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem lead_mono {t : I → S} {c : I → K} (ht : ∀ i, Lead v D (t i) 1 (c i))
    (m : I →₀ ℕ) (a : K) : Lead v D (aeval t (monomial m a)) m.degree (eval c (monomial m a)) := by
  have h : Lead v D (aeval t (monomial m (1 : K))) m.degree (eval c (monomial m 1)) := by
    induction m using Finsupp.induction_linear with
    | zero => simpa using lead_zero v D 1
    | add m n hm hn =>
      simpa only [← map_mul,monomial_mul,one_mul,map_add] using hm.mul hn
    | single i n =>
      simp only [← X_pow_eq_monomial,map_pow,aeval_X,eval_X,Finsupp.degree_single]
      exact (ht i).power n
  have ha : Lead v D (aeval t (C a)) 0 (eval c (C a)) := by
    simpa using lead_zero v D (algebraMap K S a)
  have hh := ha.mul h
  have hh' : monomial m a = C a * monomial m 1 := by rw [C_mul_monomial,mul_one]
  rw [hh',map_mul,map_mul]
  rw [zero_add] at hh
  exact hh

theorem lead_poly {t : I → S} {c : I → K} (ht : ∀ i, Lead v D (t i) 1 (c i))
    {n : ℕ} {P : MvPolynomial I K} (hp : P ∈ idealOfVars I K ^ n) :
    Lead v D (aeval t P) n (eval c (homogeneousComponent n P)) := by
  classical
  have h (s : Finset (I →₀ ℕ)) (hs : s ⊆ P.support) :
      Lead v D (∑ m ∈ s, aeval t (monomial m (coeff m P))) n
        (∑ m ∈ s with m.degree = n, eval c (monomial m (coeff m P))) := by
    induction s using Finset.induction_on with
    | empty => simp [Lead]
    | @insert m s hm ih =>
      have hg := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
      have hf := lead_mono ht m (coeff m P)
      have hle := (mem_pow_idealOfVars_iff _ _).mp hp m (hs (Finset.mem_insert_self _ _))
      rw [Finset.sum_insert hm, Finset.filter_insert]
      by_cases he : m.degree = n
      · rw [if_pos he,Finset.sum_insert (by simp [hm])]
        rw [he] at hf
        exact hf.add hg
      · rw [if_neg he]
        simpa only [zero_add] using (hf.lower (lt_of_le_of_ne hle (Ne.symm he))).add hg
  have he := h P.support le_rfl
  rw [← map_sum,← P.as_sum,← map_sum,← homogeneousComponent_apply] at he
  exact he

theorem lead_ideal (v : S →ₐ[K] K) (D : Derivation K S S)
    (n : ℕ) {x : S} (hx : x ∈ RingHom.ker v ^ (n+1)) : Lead v D x n 0 := by
  induction n generalizing x with
  | zero =>
    rw [pow_one] at hx
    simpa only [RingHom.mem_ker.mp hx] using lead_zero v D x
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro x hx y hy
      have he : Lead v D y 1 (v (D y)) := by
        rw [lead_succ]
        exact ⟨RingHom.mem_ker.mp hy,by simpa using lead_zero v D (D y)⟩
      simpa only [zero_mul] using (ih hx).mul he
    · intro x y h g; simpa only [add_zero] using h.add g

end
end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial Tube
variable {K S I : Type} [Field K] [CharZero K] [CommRing S] [Algebra K S]
    {v : S →ₐ[K] K} {t : I → S}

theorem contract {r : MvPolynomial I K} (hr : r ≠ 0)
    {n : ℕ} {P : MvPolynomial I K}
    (hp : ∀ u : I → K, eval u r ≠ 0 → ∃ D : Derivation K S S,
      (∀ i, Lead v D (t i) 1 (u i)) ∧ ∀ j < n, jet v D j (aeval t P) = 0) :
    P ∈ idealOfVars I K ^ n := by
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih =>
    have h := ih fun u hu => by
      obtain ⟨D,hd,hg⟩ := hp u hu
      exact ⟨D,hd,fun j hj => hg j (by omega)⟩
    have he : homogeneousComponent n P * r = 0 := by
      apply MvPolynomial.funext
      intro u
      rw [map_mul,map_zero]
      by_cases hu : eval u r = 0
      · rw [hu,mul_zero]
      obtain ⟨D,hd,hg⟩ := hp u hu
      have hy : Lead v D (aeval t P) n 0 :=
        ⟨fun i hi => hg _ (by omega),by rw [hg n (by omega),mul_zero]⟩
      rw [(lead_poly hd h).unique hy,zero_mul]
    have hz := (mul_eq_zero.mp he).resolve_right hr
    apply (mem_pow_idealOfVars_iff' _ _).mpr
    intro m hm
    obtain hlt|heq := Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm)
    · exact (mem_pow_idealOfVars_iff' _ _).mp h m hlt
    have h0 := congrArg (coeff m) hz
    rwa [coeff_homogeneousComponent,if_pos heq,coeff_zero] at h0

theorem params_of_der (ht : ∀ i, v (t i) = 0)
    (hd : ∀ u : I → K, ∃ D : Derivation K S S, ∀ i, v (D (t i)) = u i) :
    Parameters v.toRingHom t := by
  intro n P h
  apply contract (v := v) (t := t) one_ne_zero
  intro u _
  obtain ⟨D,hD⟩ := hd u
  refine ⟨D,fun i => lead_succ.mpr ⟨ht i,?_⟩,fun j hj => ?_⟩
  · simpa [hD] using lead_zero v D (D (t i))
  · have h' : aeval t P ∈ RingHom.ker v ^ (j+1) :=
      Ideal.pow_le_pow_right hj h
    exact (lead_ideal v D j h').2.trans (mul_zero _)

theorem all_directions [IsNoetherianRing S] [IsDomain S]
    (ht : ∀ i, v (t i) = 0)
    (ha : ∀ x : S, approx (eval₂Hom (algebraMap K S) t) (RingHom.ker v ^ 2) x)
    {r : MvPolynomial I K} (hr : r ≠ 0) {x : S}
    (h : ∀ u : I → K, eval u r ≠ 0 → ∃ D : Derivation K S S,
      (∀ i, v (D (t i)) = u i) ∧ ∀ n, jet v D n x = 0) : x = 0 := by
  let M := RingHom.ker v
  have hm : M ≠ ⊤ := RingHom.ker_ne_top _
  apply (show x ∈ (⊥ : Ideal S) → x = 0 from fun hx => hx)
  rw [← Ideal.iInf_pow_eq_bot_of_isDomain M hm,Submodule.mem_iInf]
  intro n
  obtain ⟨P,hP⟩ := approx_all _ _ ha n x
  change x - aeval t P ∈ M ^ n at hP
  have he : P ∈ idealOfVars I K ^ n := by
    apply contract (v := v) (t := t) hr
    intro u hu
    obtain ⟨D,hD,hd⟩ := h u hu
    refine ⟨D,fun i => lead_succ.mpr ⟨ht i,?_⟩,fun j hj => ?_⟩
    · simpa [hD] using lead_zero v D (D (t i))
    · have h' := (lead_ideal v D j (x := x - aeval t P) (Ideal.pow_le_pow_right hj hP)).2
      rwa [map_sub,hd,zero_sub,mul_zero,neg_eq_zero] at h'
  have hle : (idealOfVars I K).map (aeval t).toRingHom ≤ M := by
    rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change v (aeval t (X i)) = 0
    rw [aeval_X,ht]
  have hx : aeval t P ∈ M ^ n := by
    have hm := Ideal.mem_map_of_mem (aeval t).toRingHom he
    rw [Ideal.map_pow] at hm
    exact (pow_le_pow_left' hle n) hm
  simpa only [sub_add_cancel] using (M^n).add_mem hP hx

end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial
variable {K S I : Type} [Field K] [CharZero K] [CommRing S] [Algebra K S]

theorem sat [IsNoetherianRing S] (J : Ideal S) (D : Derivation K S S)
    (hJ : ∀ x ∈ J, D x ∈ J) (a : S) (ha : 1-D a ∈ J ⊔ Ideal.span {a}) :
    ∀ x : S, a*x ∈ J → x ∈ J := by
  let T (n : ℕ) : Ideal S :=
    { carrier := {x | a^n*x ∈ J}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy; change a^n*(x+y) ∈ J; rw [mul_add]; exact J.add_mem hx hy
      smul_mem' := by
        intro b x hx
        change a^n*(b*x) ∈ J
        rw [mul_left_comm]; exact J.mul_mem_left _ hx }
  have h (n : ℕ) : T n ≤ T (n+1) := by
    intro x hx
    change a^(n+1)*x ∈ J
    rw [pow_succ',mul_assoc]
    exact J.mul_mem_left _ hx
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian S S) ⟨T,monotone_nat_of_le_succ h⟩
  have hle : T (n+1) ≤ T n := (hn _ (Nat.le_succ _)).ge
  clear hn
  induction n with
  | zero =>
    intro x hx
    have hw : a^0*x ∈ J := hle (show a^1*x ∈ J by simpa using hx)
    simpa using hw
  | succ n ih =>
    apply ih
    intro x hx
    change a^n*x ∈ J
    have hg := hJ _ (show a^(n+1)*x ∈ J from hx)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow,
      smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel] at hg
    have hd : a^(n+1+1) * D x ∈ J := by
      rw [pow_succ',mul_assoc,← add_sub_cancel_right (a^(n+1)*D x)
        (x * ((↑(n+1 : ℕ) : S) * (a^n * D a))),mul_sub]
      apply J.sub_mem (J.mul_mem_left _ hg)
      rw [show a * (x * ((↑(n+1 : ℕ) : S) * (a^n * D a))) =
        ((↑(n+1 : ℕ) : S)*D a)*(a^(n+1)*x) by ring]
      exact J.mul_mem_left _ hx
    have he := J.sub_mem hg (show a^(n+1)*D x ∈ J from hle hd)
    rw [add_sub_cancel_left] at he
    have hc : D a * (a^n*x) ∈ J := by
      have h0 : (↑(n+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      apply (J.smul_mem_iff h0).mp
      rw [Algebra.smul_def,map_natCast]
      convert he using 1
      ring
    obtain ⟨u,hu,b,hb,hu'⟩ := Submodule.mem_sup.mp ha
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hb
    have h1 : (1-D a)*(a^n*x) ∈ J := by
      rw [← hu',add_mul,show a*y*(a^n*x) = y*(a^(n+1)*x) by ring]
      exact J.add_mem (J.mul_mem_right _ hu) (J.mul_mem_left _ hx)
    rw [sub_mul,one_mul] at h1
    simpa using J.add_mem h1 hc

end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial Filter
noncomputable section
variable {K S I J : Type} [Field K] [CommRing S] [Algebra K S]

theorem der_sum {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module S M]
    [Algebra R S] (s : Finset I) (d : I → Derivation R S M) (x : S) :
    (∑ i ∈ s, d i) x = ∑ i ∈ s, d i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,Derivation.add_apply,ih]

structure Jacobian (K : Type) [Field K] [Algebra K S] (t : J → S) where
  d : J → Derivation K S S
  H : S
  diff : ∀ i j, d i (t j) = @ite S (i = j) (Classical.propDecidable _) H 0
  unit : 1-H ∈ Ideal.span (Set.range t)

def cut (t : Option I → S) (c : I → K) (i : I) :=
  t (some i) - c i • t none

def slice (t : Option I → S) (c : I → K) := Ideal.span (Set.range (cut t c))

theorem slice_eq (t : Option I → S) (c : I → K) (i : I) :
    Ideal.Quotient.mk (slice t c) (t (some i)) =
      Ideal.Quotient.mk (slice t c) (algebraMap K S (c i)*t none) := by
  rw [← Algebra.smul_def]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))

theorem slice_span (t : Option I → S) (c : I → K) :
    Ideal.span (Set.range t) ≤ slice t c ⊔ Ideal.span {t none} := by
  let A := slice t c ⊔ Ideal.span {t none}
  have h : t none ∈ A := (le_sup_right : Ideal.span {t none} ≤ A)
    (Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.span_le.mpr
  rintro _ ⟨(_|i),rfl⟩
  · exact h
  · have hh : cut t c i ∈ A := (le_sup_left : slice t c ≤ A)
      (Ideal.subset_span (Set.mem_range_self i))
    change t (some i) ∈ A
    simpa only [cut,sub_add_cancel] using A.add_mem hh ((A.restrictScalars K).smul_mem (c i) h)

namespace Jacobian
variable [Fintype J] {t : J → S} (F : Jacobian K t)

def dir (u : J → K) : Derivation K S S := ∑ j, u j • F.d j

theorem dir_apply (u : J → K) (x : S) : F.dir u x = ∑ j, u j • F.d j x := by
  rw [dir,der_sum]
  rfl

theorem dir_param (u : J → K) (i : J) : F.dir u (t i) = u i • F.H := by
  classical
  rw [dir_apply,Finset.sum_eq_single i]
  · rw [F.diff]; simp
  · intro j _ hj
    rw [F.diff]; simp [hj]
  · simp

theorem at_point {v : S →ₐ[K] K} (ht : ∀ i, v (t i) = 0) : v F.H = 1 := by
  have hh : Ideal.span (Set.range t) ≤ RingHom.ker v := Ideal.span_le.mpr (by
    rintro _ ⟨i,rfl⟩; exact ht i)
  have he := RingHom.mem_ker.mp (hh F.unit)
  rw [map_sub,map_one,sub_eq_zero] at he
  exact he.symm

theorem first {v : S →ₐ[K] K} (ht : ∀ i, v (t i) = 0) (u : J → K) (i : J) :
    v (F.dir u (t i)) = u i := by
  rw [dir_param,map_smul,F.at_point ht,smul_eq_mul,mul_one]

end Jacobian

variable [Fintype I] {t : Option I → S} (F : Jacobian K t)

def direction (c : I → K) (i : Option I) : K := i.elim 1 c

def ray (F : Jacobian K t) (c : I → K) := F.dir (direction c)

theorem tangent (c : I → K) (x : S) (hx : x ∈ slice t c) :
    ray F c x ∈ slice t c := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [cut,map_sub,show ray F c (c i • t none) = c i • ray F c (t none) from (ray F c).toLinearMap.map_smul _ _,ray,F.dir_param,F.dir_param]
    simp [direction]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul b x hx h =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hx)

theorem ray_jet (c : I → K) {v : S →ₐ[K] K} (ht : ∀ i, v (t i) = 0)
    (n : ℕ) (x : S) (hx : x ∈ slice t c) : jet v (ray F c) n x = 0 := by
  induction n generalizing x with
  | zero =>
    have h : slice t c ≤ RingHom.ker v := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change v (cut t c i) = 0
      rw [cut,map_sub,map_smul,ht,ht,smul_zero,sub_zero]
    exact h hx
  | succ n ih => rw [jet_succ]; exact ih _ (tangent F c _ hx)

include F in
theorem ray_sat [IsNoetherianRing S] [CharZero K] (c : I → K) (n : ℕ) (x : S)
    (h : (t none)^n * x ∈ slice t c) : x ∈ slice t c := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    apply ih
    apply sat _ _ (tangent F c) _ _ _ h
    rw [ray,F.dir_param,show direction c none = 1 from rfl,one_smul]
    exact slice_span t c F.unit

end
end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial Filter Tube
noncomputable section
variable {K S I : Type} [NontriviallyNormedField K] [CommRing S] [Algebra K S]

theorem jet_mul_zero {v : S →ₐ[K] K} {D : Derivation K S S} {y : S}
    (h : ∀ i, jet v D i y = 0) (n : ℕ) (x : S) : jet v D n (x*y) = 0 := by
  induction n generalizing x y with
  | zero => rw [jet_zero,map_mul,show v y = 0 from h 0,mul_zero]
  | succ n ih =>
    rw [jet_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,map_add,ih h]
    rw [ih (y := D y) (fun i => by rw [← jet_succ,h]),zero_add]

theorem jet_scale {v : S →ₐ[K] K} (D : Derivation K S S) (k : K) (n : ℕ) (x : S) :
    jet v (k • D) n x = k^n * jet v D n x := by
  induction n generalizing x with
  | zero => rw [jet_zero,jet_zero,pow_zero,one_mul]
  | succ n ih =>
    rw [jet_succ,Derivation.smul_apply,map_smul,smul_eq_mul,ih,pow_succ',jet_succ,mul_assoc]

theorem clear_poly (t : Option I → S) (p : MvPolynomial I S) :
    ∃ (n : ℕ) (y : S), ∀ c : I → K,
      Ideal.Quotient.mk (slice t c) y =
      Ideal.Quotient.mk (slice t c) ((t none)^n * sp c p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,a,fun c => by rw [pow_zero,one_mul,sp_C]⟩
  | add p q h g =>
    obtain ⟨n,x,hx⟩ := h
    obtain ⟨m,y,hy⟩ := g
    refine ⟨n+m,x*t none^m+y*t none^n,fun c => ?_⟩
    rw [map_add,map_mul,map_mul,hx c,hy c,← map_mul,← map_mul,← map_add,map_add (sp c),pow_add]
    congr 1
    ring
  | mul_X p i h =>
    obtain ⟨n,x,hx⟩ := h
    refine ⟨n+1,x*t (some i),fun c => ?_⟩
    rw [map_mul,hx c,slice_eq t c i,← map_mul,map_mul (sp c),sp_X,pow_succ]
    congr 1
    ring

variable [Fintype I] {t : Option I → S} (F : Jacobian K t) (v : S →ₐ[K] K)

theorem regular_ray {x : (I → K) → S} (h : Regular x) :
    Regular (fun c => ray F c (x c)) := by
  simp only [ray,Jacobian.dir_apply,Algebra.smul_def]
  apply Regular.sum
  intro i
  refine Regular.mul ?_ (h.linear (F.d i).toLinearMap)
  cases i with
  | none => exact Regular.const (I := I) (K := K) (algebraMap K S 1)
  | some i => exact ⟨X i,fun c => sp_X c i⟩

theorem regular_jet (x : S) (n : ℕ) :
    Regular (fun c => jet v (ray F c) n x) := by
  have h (n : ℕ) : Regular (fun c => ((ray F c).toLinearMap ^ n) x) := by
    induction n with
    | zero => exact .const _
    | succ n ih => simp only [pow_succ',Module.End.mul_apply]; exact regular_ray F ih
  exact (h n).linear v.toLinearMap

variable [CharZero K] [IsDomain S] [Algebra.FiniteType K S]
    (ht : ∀ i, v (t i) = 0)
    (ha : ∀ x : S, approx (eval₂Hom (algebraMap K S) t) (RingHom.ker v ^ 2) x)
include ht ha in
theorem universal_zero (x : (I → K) → S) (hx : Regular x)
    (hh : ∀ n c, jet v (ray F c) n (x c) = 0) (c : I → K) : x c ∈ slice t c := by
  have := Algebra.FiniteType.isNoetherianRing K S
  obtain ⟨p,hp⟩ := hx
  obtain ⟨n,y,hy⟩ := clear_poly (K := K) t p
  have hz : ∀ c : I → K, ∀ j, jet v (ray F c) j y = 0 := by
    intro c j
    have he := ray_jet F c ht j _ (Ideal.Quotient.eq.mp (hy c))
    rwa [map_sub,hp,jet_mul_zero (fun i => hh i c),sub_zero] at he
  have he : y = 0 := by
    apply all_directions ht ha (X_ne_zero (R := K) none)
    intro u hu
    rw [eval_X] at hu
    let w i := u (some i) / u none
    refine ⟨u none • ray F w,?_,fun j => by rw [jet_scale,hz,mul_zero]⟩
    intro i
    rw [Derivation.smul_apply,map_smul,ray,F.first ht,smul_eq_mul]
    cases i with
    | none => exact mul_one _
    | some i => exact mul_div_cancel₀ _ hu
  apply ray_sat F c n
  have he' := hy c
  rw [he,map_zero,hp] at he'
  exact Ideal.Quotient.eq_zero_iff_mem.mp he'.symm

include ht ha F in
theorem slice_prime :
    ∀ᶠ c in residual (I → K), (slice t c).IsPrime := by
  let Z (c : I → K) := (slice t c).restrictScalars K
  have hh := general_kernel (countable_span K S) (fun n c => jet v (ray F c) n)
    (fun n x => regular_jet F v x n) Z (by
      intro J s f a he
      exact universal_zero F v ht ha _ (Regular.sum s fun i => Regular.smul (f i) (a i)) he)
  filter_upwards [hh] with c hc
  constructor
  · intro he
    have h0 := ray_jet F c ht 0 1 (by rw [he]; trivial)
    rw [jet_zero,map_one] at h0
    exact one_ne_zero h0
  · intro x y h
    exact (prime_jet (fun i => ray_jet F c ht i _ h)).imp (hc x) (hc y)

end
end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial Filter
variable {K I S : Type} [NontriviallyNormedField K] [CommRing S] [Algebra K S]

theorem SpanCountable.pi [Fintype I] (h : SpanCountable K S) :
    SpanCountable K (I → S) := by
  classical
  obtain ⟨J,hJ,a,ha⟩ := h
  refine ⟨Σ _ : I, J,inferInstance,fun v => Pi.single v.1 (a v.2),?_⟩
  intro x
  choose s f hf using fun i => ha (x i)
  refine ⟨Finset.univ.sigma s,fun v => f v.1 v.2,?_⟩
  ext i
  rw [Finset.sum_sigma,Finset.sum_apply,Finset.sum_eq_single i]
  · simpa [Finset.sum_apply] using hf i
  · intro j _ hji
    simp [Finset.sum_apply,Pi.single_eq_of_ne hji.symm]
  · simp

def lineIdeal (u : I → S) (c : I → K) :=
  Ideal.span (Set.range fun i => u i - algebraMap K S (c i))

theorem line_rel (u : I → S) (c : I → K) (p : MvPolynomial I S) :
    Ideal.Quotient.mk (lineIdeal u c) (eval u p) =
      Ideal.Quotient.mk (lineIdeal u c) (sp c p) := by
  let g := Ideal.Quotient.mk (lineIdeal u c)
  have he : g.comp (eval u) = g.comp (sp c) := by
    ext i
    · simp [sp]
    · rw [RingHom.comp_apply, RingHom.comp_apply,eval_X,sp_X]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  exact RingHom.congr_fun he p

variable [Fintype I]
noncomputable def errorForm (u : I → S) (r : S) (c : I → K) :
    (Option I → S) →ₗ[K] S where
  toFun x := r * x none - ∑ i, x (some i) * (u i - algebraMap K S (c i))
  map_add' := by intros; simp [mul_add,add_mul,Finset.sum_add_distrib]; abel
  map_smul' := by intros; simp [Algebra.smul_def,Finset.mul_sum,mul_assoc,mul_left_comm,mul_sub]

theorem error_regular (u : I → S) (r : S) (x : Option I → S) :
    Regular (fun c : I → K => errorForm u r c x) := by
  apply Regular.sub (Regular.const _)
  apply Regular.sum
  intro i
  exact Regular.mul (.const _) (Regular.sub (.const _) ⟨X i,fun c => sp_X c i⟩)

theorem line_regular [IsDomain S] [Algebra.FiniteType K S] (u : I → S) {r : S} (hr : r ≠ 0) :
    ∀ᶠ c in residual (I → K), ∀ x : S, r * x ∈ lineIdeal u c → x ∈ lineIdeal u c := by
  let L (l : Module.Dual K S) (c : I → K) := l.comp (errorForm u r c)
  let Z (c : I → K) := ((lineIdeal u c).restrictScalars K).comap
    (LinearMap.proj (R := K) (φ := fun _ : Option I => S) none)
  have h (J : Type) (s : Finset J) (f : J → MvPolynomial I K) (a : J → Option I → S)
      (he : ∀ l c, L l c (∑ j ∈ s, eval c (f j) • a j) = 0) :
      ∀ c, ∑ j ∈ s, eval c (f j) • a j ∈ Z c := by
    let x (c : I → K) := ∑ j ∈ s, eval c (f j) • a j
    have hx (i : Option I) : Regular (fun c => x c i) := by
      simp only [x,Finset.sum_apply,Pi.smul_apply]
      exact Regular.sum s fun j => Regular.smul (f j) (a j i)
    choose p hp using hx
    dsimp only at hp
    let q := C r * p none - ∑ i, p (some i) * (C (u i) - X i)
    have hq (c : I → K) : sp c q = 0 := by
      have hw : errorForm u r c (x c) = 0 := by
        by_contra hh
        obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K hh
        exact hl (he l c)
      simp only [q,map_sub,map_mul,map_sum,sp_X,sp_C,hp]
      exact hw
    have hz := (Regular.const (I := I) (0 : S)).eq_zero (fun _ => rfl) u q hq
    simp [q] at hz
    intro c
    change x c none ∈ lineIdeal u c
    rw [← Ideal.Quotient.eq_zero_iff_mem,← hp,← line_rel,hz.resolve_left hr,map_zero]
  have hh := general_kernel (SpanCountable.pi (countable_span K S)) L
    (fun l x => (error_regular u r x).linear l) Z (fun {J} => h J)
  filter_upwards [hh] with c hc x hx
  obtain ⟨b,hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  let a (i : Option I) := i.elim x b
  have he : errorForm u r c a = 0 := sub_eq_zero.mpr hb.symm
  exact hc a fun l => by rw [show L l c a = l (errorForm u r c a) from rfl,he,map_zero]

end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial Tube
noncomputable section
variable {K S I J : Type} [Field K] [CommRing S] [Algebra K S] (v : S →ₐ[K] K)

def firstOrder (x : S) := Ideal.Quotient.mk (RingHom.ker v ^ 2) x

theorem diff_lift [Algebra.FormallySmooth K S]
    (l : (S ⧸ RingHom.ker v ^ 2) →ₗ[K] K) :
    ∃ d : Derivation K S S, ∀ x : S, v x = 0 → v (d x) = l (firstOrder v x) := by
  let := v.toRingHom.toAlgebra
  have : IsScalarTower K S K := IsScalarTower.of_algebraMap_eq fun c => (v.commutes c).symm
  let f : S →ₗ[S] K := Algebra.linearMap S K
  have hf : Function.Surjective f := fun c => ⟨algebraMap K S c,v.commutes c⟩
  let s : K →ₐ[K] S := Algebra.ofId K S
  let u := (Ideal.Quotient.mkₐ K (RingHom.ker v ^ 2)).toLinearMap
  let w := LinearMap.id (R := K) (M := S) - s.toLinearMap.comp v.toLinearMap
  have hw (x : S) : w x ∈ RingHom.ker v := by
    change v (x - algebraMap K S (v x)) = 0
    rw [map_sub,v.commutes,Algebra.algebraMap_self_apply,sub_self]
  have h (x y : S) : l (u (w (x*y))) = x • l (u (w y)) + y • l (u (w x)) := by
    change _ = v x • l (u (w y)) + v y • l (u (w x))
    rw [← map_smul l,← map_smul l,← map_add,← map_smul u,
      ← map_smul u,← map_add u]
    apply congrArg l
    apply Ideal.Quotient.eq.mpr
    have he : w (x*y) - (v x • w y + v y • w x) = w x * w y := by
      change x*y - algebraMap K S (v (x*y)) - (v x • (y - algebraMap K S (v y)) +
        v y • (x - algebraMap K S (v x))) = (x - algebraMap K S (v x)) * (y - algebraMap K S (v y))
      rw [map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]
      ring
    rw [he,pow_two]
    exact Ideal.mul_mem_mul (hw _) (hw _)
  let D := Derivation.mk' (l.comp (u.comp w)) h
  obtain ⟨L,hL⟩ := Module.projective_lifting_property f D.liftKaehlerDifferential hf
  refine ⟨L.compDer (KaehlerDifferential.D K S),fun x hx => ?_⟩
  have hd := LinearMap.congr_fun hL (KaehlerDifferential.D K S x)
  rw [D.liftKaehlerDifferential_comp_D] at hd
  apply hd.trans
  change l (firstOrder v (x-algebraMap K S (v x))) = _
  rw [hx,map_zero,sub_zero]

structure Frame (v : S →ₐ[K] K) (t : I → S) : Prop where
  zero : ∀ i, v (t i) = 0
  spans : ∀ x, approx (eval₂Hom (algebraMap K S) t) (RingHom.ker v ^ 2) x
  dual : ∀ u : I → K, ∃ d : Derivation K S S, ∀ i, v (d (t i)) = u i

theorem approx_of_span [Fintype I] (t : I → S) (x : S)
    (h : firstOrder v x ∈ Submodule.span K (Set.range (firstOrder v ∘ t))) :
    approx (eval₂Hom (algebraMap K S) t) (RingHom.ker v ^ 2) x := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  refine ⟨∑ i, C (c i) * X i, Ideal.Quotient.eq.mp ?_⟩
  rw [map_sum]
  simp only [map_mul,eval₂Hom_C,eval₂Hom_X']
  change firstOrder v x = Ideal.Quotient.mkₐ K _ _
  rw [← hc,map_sum]
  simp only [Function.comp_apply,firstOrder,map_mul,AlgHom.commutes,Algebra.smul_def]
  rfl

theorem frame [Algebra.Smooth K S] :
    ∃ (I : Type) (_ : Fintype I) (t : I → S), Frame v t := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := S)
  let a (x : s) := x.val - algebraMap K S (v x.val)
  obtain ⟨I,k,hk,hspan,hli⟩ := exists_linearIndependent' K (firstOrder v ∘ a)
  have : Finite I := Finite.of_injective _ hk
  let := Fintype.ofFinite I
  let t := a ∘ k
  have ht (i : I) : v (t i) = 0 := by simp [t,a]
  refine ⟨I,‹_›,t,ht,?_,?_⟩
  · intro x
    have hx : x ∈ Algebra.adjoin K (s : Set S) := by rw [hs]; trivial
    have hc (r : K) :
        approx (eval₂Hom (algebraMap K S) t) (RingHom.ker v ^ 2) (algebraMap K S r) :=
      ⟨C r,by rw [eval₂Hom_C,sub_self]; exact Ideal.zero_mem _⟩
    induction hx using Algebra.adjoin_induction with
    | algebraMap c => exact hc c
    | add x y _ _ h₁ h₂ => exact approx_add _ _ h₁ h₂
    | mul x y _ _ h₁ h₂ => exact approx_mul _ _ h₁ h₂
    | mem x hx =>
      have hm : firstOrder v (a ⟨x,hx⟩) ∈ Submodule.span K (Set.range (firstOrder v ∘ t)) := by
        rw [show firstOrder v ∘ t = (firstOrder v ∘ a) ∘ k from rfl,hspan]
        exact Submodule.subset_span (Set.mem_range_self _)
      simpa only [a,sub_add_cancel] using
        approx_add _ _ (approx_of_span v t _ hm) (hc (v x))
  · intro u
    let l := (Finsupp.linearCombination K u).comp hli.repr
    obtain ⟨m,hm⟩ := l.exists_extend
    obtain ⟨D,hD⟩ := diff_lift v m
    refine ⟨D,fun i => ?_⟩
    rw [hD _ (ht i)]
    let b := (firstOrder v ∘ a) ∘ k
    have he := LinearMap.congr_fun hm ⟨b i,Submodule.subset_span (Set.mem_range_self _)⟩
    apply he.trans
    rw [show l _ = _ from LinearMap.comp_apply _ _ _, hli.repr_eq_single i _ rfl]; simp

end
end MO364658.Cut

namespace MO364658.Cut
open Filter
noncomputable section
variable {K S I E : Type} [Field K] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    [Fintype I] (t : I → S)

def IndependentAt (φ : S →ₐ[K] E) :=
  ∀ w : I → E, (∀ d : Derivation K S S, ∑ i, w i * φ (d (t i)) = 0) → ∀ i, w i = 0

theorem diagonal (φ : S →ₐ[K] E) (h : IndependentAt t φ)
    (s : Finset I) : ∃ (H : S) (D : I → Derivation K S S),
      φ H ≠ 0 ∧ ∀ i ∈ s, ∀ j ∈ s, D i (t j) = @ite S (i = j) (Classical.propDecidable _) H 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨H,D,hH,hD⟩ := ih
    let Y (d : Derivation K S S) := H • d - ∑ j ∈ s, d (t j) • D j
    have he (d : Derivation K S S) (j : I) :
        Y d (t j) = H * d (t j) - ∑ k ∈ s, d (t k) * D k (t j) := by
      unfold Y; rw [Derivation.sub_apply,der_sum]
      rfl
    obtain ⟨d,hd⟩ : ∃ d, φ (Y d (t i)) ≠ 0 := by
      by_contra! hn
      let w (j : I) := (if j = i then φ H else 0) -
        (if j ∈ s then φ (D j (t i)) else 0)
      have hw (d : Derivation K S S) : ∑ j, w j * φ (d (t j)) = 0 := by
        simp only [w,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
          Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_filter,Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        have hg := hn d
        rw [he,map_sub,map_mul,map_sum] at hg
        simpa only [map_mul,mul_comm (φ (d _))] using hg
      have hh := h w hw i
      simp [w,hi,hH] at hh
    have h0 (j : I) (hj : j ∈ s) : Y d (t j) = 0 := by
      rw [he,Finset.sum_eq_single_of_mem j hj,hD j hj j hj,if_pos rfl,mul_comm,sub_self]
      intro k hk hkj
      rw [hD k hk j hj,if_neg hkj,mul_zero]
    let G := Y d (t i)
    refine ⟨H*G,fun k => if k = i then H • Y d else G • D k - D k (t i) • Y d,
      by rw [map_mul]; exact mul_ne_zero hH hd,?_⟩
    intro k hk j hj
    dsimp only
    by_cases hki : k = i
    · subst k
      rw [if_pos rfl,Derivation.smul_apply,smul_eq_mul]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [if_pos rfl]
      rw [h0 j hj,mul_zero,if_neg (by rintro rfl; exact hi hj)]
    rw [if_neg hki,Derivation.sub_apply,Derivation.smul_apply,Derivation.smul_apply,
      smul_eq_mul,smul_eq_mul]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [if_neg hki,mul_comm G,sub_self]
    have hk' := (Finset.mem_insert.mp hk).resolve_left hki
    rw [h0 j hj,hD k hk' j hj,mul_zero,sub_zero]
    split <;> simp [mul_comm]

def diagIdeal (K : Type) [Field K] [Algebra K S] (t : I → S) : Ideal S where
  carrier := {H | ∃ D : I → Derivation K S S,
    ∀ i j, D i (t j) = @ite S (i = j) (Classical.propDecidable _) H 0}
  zero_mem' := by exact ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨d,hd⟩ ⟨e,he⟩
    exact ⟨d+e,fun i j => by rw [Pi.add_apply,Derivation.add_apply,hd,he]; split <;> simp⟩
  smul_mem' := by
    rintro a x ⟨d,hd⟩
    exact ⟨a • d,fun i j => by rw [Pi.smul_apply,Derivation.smul_apply,hd]; split <;> simp⟩

theorem jacobian_of_points (h : ∀ (E : Type) [Field E] [Algebra K E] (φ : S →ₐ[K] E),
    (∀ i, φ (t i) = 0) → IndependentAt t φ) : Nonempty (Jacobian K t) := by
  let J := Ideal.span (Set.range t)
  have htop : diagIdeal K t ⊔ J = ⊤ := by
    by_contra hn
    obtain ⟨m,hm,hl⟩ := Ideal.exists_le_maximal _ hn
    let := Ideal.Quotient.field m
    let φ := Ideal.Quotient.mkₐ K m
    have hz (i : I) : φ (t i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_right.trans hl) (Ideal.subset_span (Set.mem_range_self i)))
    obtain ⟨H,D,hH,hD⟩ := diagonal t φ (h _ φ hz) Finset.univ
    exact hH (Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_left.trans hl)
      ⟨D,fun i j => hD i (Finset.mem_univ _) j (Finset.mem_univ _)⟩))
  obtain ⟨H,⟨D,hD⟩,x,hx,he⟩ := Submodule.mem_sup.mp
    (show (1 : S) ∈ diagIdeal K t ⊔ J by rw [htop]; trivial)
  exact ⟨D,H,hD,by rw [← he,add_sub_cancel_left]; exact hx⟩

end
end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial TrivSqZeroExt
variable {K E I : Type} [Field K] [Field E] [Algebra K E] [CharZero E]

theorem smooth_field (R E : Type) [CommRing R] [IsDomain R] [Field E] [CharZero E]
    [Algebra R E] (hi : Function.Injective (algebraMap R E)) :
    Algebra.FormallySmooth R E := by
  let F := FractionRing R
  let u : F →+* E := IsFractionRing.lift hi
  let := u.toAlgebra
  have : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq
    fun x => (IsFractionRing.lift_algebraMap hi x).symm
  have : CharZero F := by
    constructor
    intro m n h
    have h' := congrArg u h
    rw [map_natCast,map_natCast] at h'
    exact Nat.cast_injective (R := E) h'
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F E
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth F E :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  have : Algebra.FormallySmooth R F :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
  exact Algebra.FormallySmooth.comp R F E

set_option maxHeartbeats 800000 in
theorem vary {x : I → E} (hi : AlgebraicIndependent K x) (v : I → E) :
    ∃ δ : Derivation K E E, ∀ i, δ (x i) = v i := by
  let P := MvPolynomial I K
  let D := TrivSqZeroExt E E
  let a : P →ₐ[K] E := aeval x
  let y : I → D := fun i => (x i,v i)
  let b : P →ₐ[K] D := MvPolynomial.aeval (R := K) y
  let π : D →ₐ[K] E := fstHom K E E
  have ha (i : I) : a (X i) = x i := MvPolynomial.aeval_X x i
  have hb (i : I) : b (X i) = y i :=
    MvPolynomial.aeval_X (R := K) y i
  have hπ : π.comp b = a := by
    ext i
    rw [AlgHom.comp_apply,hb,ha]; rfl
  let := a.toRingHom.toAlgebra
  let := b.toRingHom.toAlgebra
  have : Algebra.FormallySmooth P E := smooth_field P E hi
  let f : D →ₐ[P] E := { π.toRingHom with commutes' := AlgHom.congr_fun hπ }
  have hf : Function.Surjective f := fun x => ⟨(x,0),rfl⟩
  have hn : IsNilpotent (RingHom.ker f) := ⟨2,kerIdeal_sq E E⟩
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id P E) f hf hn
  have hg (z : E) : (g z).fst = z :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id P E) f hf hn z
  have he (z : P) : g (a z) = b z := g.commutes z
  let w : E →ₐ[K] D := { g.toRingHom with
    commutes' := by
      intro c
      have h := he (C c)
      change g (algebraMap K E c) = algebraMap K D c
      rw [← a.commutes,← b.commutes]
      exact h
    }
  let l : E →ₗ[K] E :=
    { toFun := fun x => (w x).snd
      map_add' := fun x y => by rw [map_add,snd_add]
      map_smul' := fun c y => by rw [map_smul,snd_smul]; rfl }
  have hl (y z : E) : l (y*z) = y • l z + z • l y := by
    change (g (y*z)).snd = y * (g z).snd + z * (g y).snd
    rw [map_mul,snd_mul,hg,hg]
    change y * (g z).snd + (g y).snd * z = _
    rw [mul_comm (g y).snd]
  refine ⟨Derivation.mk' l hl,?_⟩
  intro i
  change (g (x i)).snd = _
  have h := he (X i)
  rw [ha,hb] at h
  rw [h]; rfl

end MO364658.Cut

namespace MO364658.Cut
open KaehlerDifferential
variable {K E S : Type} [Field K] [Field E] [CommRing S] [Algebra K S] [Algebra K E]

theorem detect [Algebra.FormallySmooth K S] [Algebra S E] [IsScalarTower K S E]
    (L : Ω[S⁄K] →ₗ[S] E) (z : Ω[S⁄K])
    (h : ∀ w : Ω[S⁄K] →ₗ[S] S, algebraMap S E (w z) = 0) :
    L z = 0 := by
  obtain ⟨a,ha⟩ := Module.projective_def.mp (inferInstance : Module.Projective S Ω[S⁄K])
  rw [← ha z,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,Algebra.smul_def]
  have he : algebraMap S E (a z i) = 0 := h ((Finsupp.lapply i).comp a)
  rw [he,zero_mul]

theorem detect_sum [Algebra.FormallySmooth K S] {I : Type} [Fintype I] (φ : S →ₐ[K] E)
    (s : I → S) (c : I → E) (δ : Derivation K E E)
    (h : ∀ w : Derivation K S S, ∑ i, c i * φ (w (s i)) = 0) :
    ∑ i, c i * δ (φ (s i)) = 0 := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower K S E := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  let d : Derivation K S E := Derivation.mk' (δ.toLinearMap.comp φ.toLinearMap) (by
    intro x y
    change δ (φ (x*y)) = φ x * δ (φ y) + φ y * δ (φ x)
    rw [map_mul,Derivation.leibniz]; rfl)
  obtain ⟨a,ha⟩ := Module.projective_def.mp (inferInstance : Module.Projective S Ω[S⁄K])
  let L := d.liftKaehlerDifferential
  have hm (i : I) : δ (φ (s i)) =
      ∑ j ∈ (a (D K S (s i))).support, φ (a (D K S (s i)) j) * L j := by
    change d (s i) = _
    rw [← Derivation.liftKaehlerDifferential_comp_D d (s i)]
    change L (D K S (s i)) = _
    conv => lhs; rw [← ha (D K S (s i))]
    rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]; rfl
  classical
  let t := Finset.univ.biUnion fun i => (a (D K S (s i))).support
  have hn (i : I) : δ (φ (s i)) = ∑ j ∈ t, φ (a (D K S (s i)) j) * L j := by
    rw [hm i]
    refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i => (a (D K S (s i))).support)
      (Finset.mem_univ i)) ?_
    intro j _ hj
    rw [Finsupp.notMem_support_iff.mp hj,map_zero,zero_mul]
  simp_rw [hn,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul]
  have he : ∑ i, c i * φ (a (D K S (s i)) j) = 0 :=
    h (((Finsupp.lapply j).comp a).compDer (D K S))
  rw [he,zero_mul]

end MO364658.Cut

namespace MO364658.Cut
open Tube MvPolynomial Cardinal Algebra
variable {K S I E : Type} [Field K] [CommRing S] [Algebra K S]
    {v : S →ₐ[K] K} {t : I → S}

theorem deriv_lower (d : Derivation K S S) (m : Ideal S) (n : ℕ) (x : S)
    (hx : x ∈ m ^ (n+1)) : d x ∈ m ^ n := by
  induction n generalizing x with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      apply Ideal.add_mem _ (Ideal.mul_mem_right _ _ hy)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hz (ih y hy)
    · intro x y hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy

theorem Frame.vanish [IsNoetherianRing S] [IsDomain S] (F : Frame v t)
    (d : Derivation K S S) (hd : ∀ i, d (t i) = 0) (x : S) : d x = 0 := by
  let m := RingHom.ker v
  apply (show d x ∈ (⊥ : Ideal S) → d x = 0 from fun h => h)
  rw [← Ideal.iInf_pow_eq_bot_of_isDomain m (RingHom.ker_ne_top _),Submodule.mem_iInf]
  intro n
  obtain ⟨P,hP⟩ := approx_all _ _ F.spans (n+1) x
  have he : d (aeval t P) = 0 := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q h g => rw [map_add,map_add,h,g,add_zero]
    | mul_X p i h => rw [map_mul,aeval_X,Derivation.leibniz,h,hd,smul_zero,smul_zero,add_zero]
  have hh := deriv_lower d m n (x-aeval t P) hP
  rwa [map_sub,he,sub_zero] at hh

variable [Fintype I] [CharZero K] [Algebra.Smooth K S] [IsDomain S]

theorem Frame.indep [Field E] [Algebra K E] (F : Frame v t) (φ : S →ₐ[K] E)
    (he : ∀ x : S, φ x = algebraMap K E (v x)) : IndependentAt t φ := by
  classical
  intro w hw i
  obtain ⟨d,hd⟩ := F.dual (fun j => if j = i then 1 else 0)
  have h := hw d
  simpa only [he,hd,apply_ite (algebraMap K E),map_one,map_zero,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

set_option maxHeartbeats 800000 in
theorem Frame.dim (F : Frame v t) : trdeg K S ≤ #I := by
  classical
  have := Algebra.FiniteType.isNoetherianRing K S
  obtain ⟨H,D,hn,hd⟩ := diagonal _ v (F.indep v (by simp)) Finset.univ
  have hder (d : Derivation K S S) (x : S) :
      H * d x - ∑ i, d (t i) * D i x = 0 := by
    let δ := H • d - ∑ i, d (t i) • D i
    have hh (z : S) : δ z = H * d z - ∑ i, d (t i) * D i z := by
      unfold δ; rw [Derivation.sub_apply,der_sum]
      rfl
    rw [← hh]
    apply F.vanish δ
    intro i
    rw [hh,Finset.sum_eq_single i,hd _ (Finset.mem_univ _) _ (Finset.mem_univ _),if_pos rfl,mul_comm,sub_self]
    · intro j hj hji
      rw [hd j hj _ (Finset.mem_univ _),if_neg hji,mul_zero]
    · simp
  let E := FractionRing S
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let φ : S →ₐ[K] E := IsScalarTower.toAlgHom K S E
  have ht : AlgebraicIndependent K t := by
    apply (injective_iff_map_eq_zero (aeval (R := K) t)).mpr
    intro P hP
    apply MvPolynomial.ext
    intro m
    have h := params_of_der F.zero F.dual (m.sum (fun _ e => e)+1) P
      (by change aeval t P ∈ _; rw [hP]; exact Ideal.zero_mem _)
    rw [coeff_zero]
    exact (mem_pow_idealOfVars_iff' _ _).mp h m (Nat.lt_succ_self _)
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range t)) S := by
    constructor
    intro x
    by_contra h
    have hi := AlgebraicIndependent.option_iff.mpr ⟨ht,show Transcendental
      (Algebra.adjoin K (Set.range t)) x from h⟩
    have hi' := hi.map' (f := φ) (IsFractionRing.injective S E)
    obtain ⟨δ,hδ⟩ := vary hi' (fun i => Option.elim i 1 (fun _ => 0))
    let b := fun i : Option I => i.elim x t
    let w := fun i : Option I => i.elim (φ H) (fun j => - φ (D j x))
    have hh (d : Derivation K S S) : ∑ i, w i * φ (d (b i)) = 0 := by
      rw [Fintype.sum_option]
      have hd' := congrArg φ (hder d x)
      rw [map_sub,map_mul,map_sum,map_zero,sub_eq_add_neg,← Finset.sum_neg_distrib] at hd'
      refine Eq.trans (congrArg (φ H * φ (d x) + ·) (Finset.sum_congr rfl ?_)) hd'
      intro i _
      change -φ (D i x) * φ (d (t i)) = -φ (d (t i)*D i x)
      rw [map_mul,neg_mul,mul_comm]
    have hq := detect_sum φ b w δ hh
    rw [Fintype.sum_option] at hq
    have h1 : δ (φ x) = 1 := hδ none
    have h0 (i : I) : δ (φ (t i)) = 0 := hδ (some i)
    simp only [w,b,Option.elim_none,Option.elim_some,h1,h0,mul_one,mul_zero,Finset.sum_const_zero,
      add_zero] at hq
    exact hn (by rw [(map_eq_zero_iff φ (IsFractionRing.injective S E)).mp hq,map_zero])
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range t)).trans mk_range_le

end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial Filter
open scoped nonZeroDivisors
variable {I K : Type} [NontriviallyNormedField K]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
theorem generic_field (B : Set (I → K)) (h : ¬ ∀ᶠ c in residual (I → K), c ∉ B)
    (E : B → Type) [∀ c, Field (E c)] [∀ c, Algebra K (E c)] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (f : (∀ c, E c) →ₐ[K] L),
      AlgebraicIndependent K (fun i => f (fun c => algebraMap K (E c) (c.val i))) := by
  let R := ∀ c, E c
  let a (i : I) : R := fun c => algebraMap K (E c) (c.val i)
  let φ : MvPolynomial I K →ₐ[K] R := aeval a
  have he (P : MvPolynomial I K) (c : B) :
      (φ P) c = algebraMap K (E c) (eval c.val P) := by
    induction P using MvPolynomial.induction_on with
    | C x => rw [eval_C]; exact congrFun (φ.commutes x) c
    | add p q hp hq => rw [map_add,Pi.add_apply,hp,hq,map_add,map_add]
    | mul_X p i hp =>
      rw [map_mul,Pi.mul_apply,hp,map_mul,eval_X,map_mul]
      exact congrArg (algebraMap K (E c) (eval c.val p) * ·) (congrFun (aeval_X a i) c)
  let M := (nonZeroDivisors (MvPolynomial I K)).map φ.toRingHom
  have hd : Disjoint ((⊥ : Ideal R) : Set R) (M : Set R) := by
    rw [Set.disjoint_left]
    rintro _ h0 ⟨P,hP,rfl⟩
    apply h
    filter_upwards [avoid_poly (nonZeroDivisors.ne_zero hP)] with c hc hb
    have he' := he P ⟨c,hb⟩
    rw [show φ P = 0 from h0,Pi.zero_apply] at he'
    exact (map_ne_zero (algebraMap K (E ⟨c,hb⟩))).mpr hc he'.symm
  obtain ⟨m,hm,_,hd'⟩ := Ideal.exists_le_prime_disjoint ⊥ M hd
  let L := FractionRing (R ⧸ m)
  let f : R →ₐ[K] L := (IsScalarTower.toAlgHom K (R ⧸ m) L).comp (Ideal.Quotient.mkₐ K m)
  refine ⟨L,inferInstance,inferInstance,f,?_⟩
  have hw : aeval (fun i => f (a i)) = f.comp φ := by
    ext i; simp [φ]
  change Function.Injective (aeval (R := K) (fun i => f (a i)))
  rw [hw]
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra hn
  have he : Ideal.Quotient.mk m (φ p) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ m) L)).mp hp
  exact Set.disjoint_left.mp hd' (Ideal.Quotient.eq_zero_iff_mem.mp he)
    ⟨p,mem_nonZeroDivisors_of_ne_zero hn,rfl⟩

end MO364658.Cut

namespace MO364658.Cut
open Filter
variable {K S I J E : Type} [Field K] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    [Fintype I] [Fintype J] (g : I → S) (b : J → S)

def mix (c : I × J → K) (i : I) := g i - ∑ j, c (i,j) • b j

theorem transfer [Algebra.FormallySmooth K S] (φ : S →ₐ[K] E)
    (c : I × J → E) (w : I → E) (δ : Derivation K E E)
    (h : ∀ d : Derivation K S S, ∑ i, w i * (φ (d (g i)) - ∑ j, c (i,j) * φ (d (b j))) = 0) :
    ∑ i, w i * (δ (φ (g i)) - ∑ j, c (i,j) * δ (φ (b j))) = 0 := by
  let a := Sum.elim g b
  let u := Sum.elim w (fun j => -∑ i, w i * c (i,j))
  have he (f : S → E) : ∑ k, u k * f (a k) =
      ∑ i, w i * (f (g i) - ∑ j, c (i,j) * f (b j)) := by
    simp only [Fintype.sum_sum_type,a,u,Sum.elim_inl,Sum.elim_inr,neg_mul,Finset.sum_neg_distrib,
      mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset J)), sub_eq_add_neg]
  rw [← he (fun x => δ (φ x))]
  exact detect_sum φ a u δ (fun d => (he (fun x => φ (d x))).trans (h d))

theorem generically_independent [Algebra.FormallySmooth K S] [CharZero E]
    (φ : S →ₐ[K] E) {c : I × J → E} (hc : AlgebraicIndependent K c)
    (hz : ∀ i, φ (g i) - ∑ j, c (i,j) * φ (b j) = 0)
    (w : I → E) (hw : ∀ d : Derivation K S S,
      ∑ i, w i * (φ (d (g i)) - ∑ j, c (i,j) * φ (d (b j))) = 0)
    (j : J) (hj : φ (b j) ≠ 0) (i : I) : w i = 0 := by
  classical
  obtain ⟨δ,hδ⟩ := vary hc (fun k => if k = (i,j) then 1 else 0)
  have he (k : I) : δ (φ (g k)) - ∑ l, c (k,l) * δ (φ (b l)) =
      if k = i then φ (b j) else 0 := by
    rw [sub_eq_zero.mp (hz k)]
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,hδ,Finset.sum_add_distrib,
      add_sub_cancel_left,Prod.mk.injEq]
    by_cases hk : k = i <;> simp [hk]
  have hh := transfer g b φ c w δ hw
  simp only [he,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
  exact (mul_eq_zero.mp hh).resolve_right hj

end MO364658.Cut

namespace MO364658.Cut
open Filter
variable {K S I J P : Type} [NontriviallyNormedField K] [CharZero K] [CommRing S]
    [Algebra K S] [Fintype I] [Fintype J] (g : I → S) (b : J → S)
    (index : I × J → P)

theorem nonzero_pi {B L : Type} [Field L] {E : B → Type} [∀ c, Field (E c)]
    [∀ c, Algebra K (E c)] [Algebra K L] (f : (∀ c, E c) →ₐ[K] L)
    (x : ∀ c, E c) (h : ∀ c, x c ≠ 0) : f x ≠ 0 := by
  apply left_ne_zero_of_mul_eq_one (b := f (fun c => (x c)⁻¹))
  rw [← map_mul,show x * (fun c => (x c)⁻¹) = 1 by ext c; exact mul_inv_cancel₀ (h c),map_one]

theorem pointwise_mix {L : Type} [Field L] [Algebra K L] {B : Set (P → K)}
    {E : B → Type} [∀ c, Field (E c)] [∀ c, Algebra K (E c)]
    (f : (∀ c, E c) →ₐ[K] L) (φ : ∀ c, S →ₐ[K] E c)
    (hz : ∀ c i, φ c (mix g b (c.val ∘ index) i) = 0) (i : I) :
    let ψ := f.comp (AlgHom.pi φ)
    ψ (g i) - ∑ j, f (fun c => algebraMap K (E c) (c.val (index (i,j)))) * ψ (b j) = 0 := by
  simp only [AlgHom.comp_apply,← map_mul,← map_sum,← map_sub]
  refine (congrArg f ?_).trans (map_zero f)
  ext c
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,AlgHom.pi_apply,Pi.zero_apply]
  simpa only [mix,map_sub,map_sum,map_smul,Function.comp_apply,Algebra.smul_def,map_mul,AlgHom.commutes] using hz c i

def Bad (i : I) (j : J) (c : P → K) :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (φ : S →ₐ[K] E) (w : I → E),
    (∀ i, φ (mix g b (c ∘ index) i) = 0) ∧ φ (b j) ≠ 0 ∧ w i ≠ 0 ∧
    ∀ d : Derivation K S S, ∑ k, w k * φ (d (mix g b (c ∘ index) k)) = 0

set_option maxHeartbeats 1400000 in
theorem avoid_bad [Algebra.FormallySmooth K S] (hi : Function.Injective index) (i : I) (j : J) :
    ∀ᶠ c in residual (P → K), ¬ Bad g b index i j c := by
  by_contra hn
  let B := {c : P → K | Bad g b index i j c}
  choose E hE hA φ w hz hb hw hd using (fun c : B => c.property)
  obtain ⟨L,hL,hL',f,hf⟩ := generic_field B hn E
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let ψ := f.comp (AlgHom.pi φ)
  let a (k : I × J) := f (fun c => algebraMap K (E c) (c.val (index k)))
  let u (k : I) := f (fun c => w c k)
  have h (d : Derivation K S S) :
      ∑ k, u k * (ψ (d (g k)) - ∑ l, a (k,l) * ψ (d (b l))) = 0 := by
    simp only [u,a,ψ,AlgHom.comp_apply,← map_mul,← map_sum,← map_sub]
    refine (congrArg f ?_).trans (map_zero f)
    ext c
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,AlgHom.pi_apply,Pi.zero_apply]
    simp only [mix,map_sub,map_sum,Derivation.map_smul,map_smul,Function.comp_apply] at hd
    simpa only [
      Algebra.smul_def] using hd c d
  exact nonzero_pi f (fun c => w c i) hw
    (generically_independent g b ψ (hf.comp index hi) (pointwise_mix g b index f φ hz)
      u h j (nonzero_pi f (fun c => φ c (b j)) hb) i)

theorem bertini [Algebra.FormallySmooth K S] (hi : Function.Injective index)
    (h0 : ∀ (c : P → K) (E : Type) [Field E] [Algebra K E] (φ : S →ₐ[K] E),
      (∀ i, φ (mix g b (c ∘ index) i) = 0) → (∀ j, φ (b j) = 0) →
      IndependentAt (mix g b (c ∘ index)) φ) :
    ∀ᶠ c in residual (P → K), Nonempty (Jacobian K (mix g b (c ∘ index))) := by
  have h := eventually_all.mpr fun i => eventually_all.mpr fun j => avoid_bad (K := K) g b index hi i j
  filter_upwards [h] with c hc
  apply jacobian_of_points
  intro E _ _ φ hz
  by_cases hb : ∀ j, φ (b j) = 0
  · exact h0 c E φ hz hb
  push Not at hb
  obtain ⟨j,hj⟩ := hb
  intro w hw i
  by_contra hn
  exact hc i j ⟨E,inferInstance,inferInstance,φ,w,hz,hj,hn,hw⟩

end MO364658.Cut

namespace MO364658.Cut
open Filter
variable {K S I : Type} [Field K] [CommRing S] [Algebra K S] [Fintype I] {t : I → S}

set_option maxHeartbeats 800000 in
theorem Jacobian.smooth [Algebra.Smooth K S] (F : Jacobian K t) :
    Algebra.Smooth K (S ⧸ Ideal.span (Set.range t)) := by
  let J := Ideal.span (Set.range t)
  have : Algebra.FiniteType K (S ⧸ J) := .of_surjective (Ideal.Quotient.mkₐ K J)
    Ideal.Quotient.mk_surjective
  have : Algebra.FinitePresentation K (S ⧸ J) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨?_,inferInstance⟩
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ N hN f
  let π := Ideal.Quotient.mkₐ K J
  let ρ := Ideal.Quotient.mkₐ K N
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.comp_surjective K S N hN (f.comp π)
  have he (x : S) : ρ (g x) = f (π x) := AlgHom.congr_fun hg x
  have hn (x : S) (hx : x ∈ J) : g x ∈ N :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((he x).trans (by rw [show π x = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]))
  have ht (i : I) : g (t i) ∈ N := hn _ (Ideal.subset_span (Set.mem_range_self i))
  let D x := ∑ i, g (t i) * g (F.d i x)
  have hd (x : S) : D x ∈ N := Ideal.sum_mem _ fun i _ => N.mul_mem_right _ (ht i)
  have h0 (x y : B) (hx : x ∈ N) (hy : y ∈ N) : x*y = 0 := by
    have h := Ideal.mul_mem_mul hx hy
    rw [← pow_two,hN] at h
    exact h
  have hmul (x y : S) : D (x*y) = g x * D y + g y * D x := by
    simp only [D,Derivation.leibniz,smul_eq_mul,map_add,map_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  let u : S →ₐ[K] B := {
    toFun := fun x => g x - D x
    map_zero' := by simp [D]
    map_one' := by simp [D]
    map_add' := by intros; simp [D,mul_add,Finset.sum_add_distrib]; abel
    map_mul' := by
      intro x y
      rw [map_mul,hmul,sub_mul,mul_sub,mul_sub,h0 _ _ (hd x) (hd y)]
      ring
    commutes' := by intro x; simp [D] }
  have hu : J ≤ RingHom.ker u := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change g (t i) - D (t i) = 0
    have h1 : D (t i) = g (t i) * g F.H := by
      unfold D; rw [Finset.sum_eq_single i]
      · rw [F.diff,if_pos rfl]
      · intro j _ hj; rw [F.diff,if_neg hj,map_zero,mul_zero]
      · simp
    rw [h1,← mul_one_sub,← map_one g,← map_sub]
    exact h0 _ _ (ht i) (hn _ F.unit)
  refine ⟨Ideal.Quotient.liftₐ J u hu,?_⟩
  ext x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  change ρ (g x - D x) = f (π x)
  rw [map_sub,he,show ρ (D x) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hd x),sub_zero]

end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial Cardinal Algebra Filter
variable {K T L I J : Type} [Field K] [CommRing T] [Algebra K T] [IsDomain T]
    [Field L] [Algebra K L]

theorem lift_independent (φ : T →ₐ[K] L) (x : I → T) (r : T) (hr : r ≠ 0)
    (hz : φ r = 0) (h : AlgebraicIndependent K (φ ∘ x)) :
    #(Option I) ≤ trdeg K T := by
  have ha : Transcendental (Algebra.adjoin K (Set.range x)) r := by
    intro he
    obtain ⟨u,hu,z,hz'⟩ := he.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hr)
    have hu' : φ u.val = 0 := by
      change u.val = r*z at hz'
      rw [hz',map_mul,hz,zero_mul]
    obtain ⟨P,hP⟩ := (show u.val ∈ (aeval (R := K) x).range by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact u.2)
    change aeval x P = u.val at hP
    have hw : aeval (R := K) (φ ∘ x) = φ.comp (aeval x) := by ext; simp
    have hp : P = 0 := h (by rw [hw,AlgHom.comp_apply,hP,hu',map_zero])
    exact hu (Subtype.ext (hP.symm.trans (by rw [hp,map_zero]; rfl)))
  exact (AlgebraicIndependent.option_iff.mpr ⟨AlgebraicIndependent.of_comp φ h,ha⟩).cardinalMk_le_trdeg

variable [Fintype I] [Fintype J]

set_option maxHeartbeats 800000 in
theorem no_generic_zero (φ : T →ₐ[K] L) (r : T) (hr : r ≠ 0)
    (hz : φ r = 0) (t : I → T) (b : J → T) (j : J) (hj : b j = 1)
    (a : I × J → L) (ha : AlgebraicIndependent K a)
    (he : ∀ i, φ (t i) - ∑ l, a (i,l)*φ (b l) = 0) (hd : trdeg K T ≤ #I) : False := by
  classical
  let M := I × {l : J // l ≠ j}
  let P := MvPolynomial M T
  let u : M → L := fun k => a (k.1,k.2.val)
  let ψ : P →ₐ[K] L := {
    eval₂Hom φ.toRingHom u with
    commutes' := by
      intro c
      change eval₂Hom _ _ (C (algebraMap K T c)) = _
      rw [eval₂Hom_C]
      exact φ.commutes c }
  have hC (x : T) : ψ (C x) = φ x := eval₂Hom_C _ _ _
  let Y (i : I) (l : J) : P := if h : l = j then 0 else X (i,⟨l,h⟩)
  have hY (i : I) (l : J) : ψ (Y i l) = a (i,l) - if l = j then a (i,j) else 0 := by
    by_cases h : l = j
    · subst l; simp [Y]
    unfold Y; rw [dif_neg h,if_neg h,sub_zero]
    exact eval₂Hom_X' _ _ _
  let x (k : I × J) : P := if k.2 = j then C (t k.1) - ∑ l, Y k.1 l*C (b l) else Y k.1 k.2
  have hx : ψ ∘ x = a := by
    funext ⟨i,l⟩
    change ψ (if l = j then C (t i) - ∑ k, Y i k*C (b k) else Y i l) = _
    split
    · rename_i h; subst l
      rw [map_sub,hC,map_sum]
      simp only [map_mul,hY,hC,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true,hj,map_one,mul_one,sub_eq_zero.mp (he i),sub_sub_cancel]
    · rename_i h; rw [hY,if_neg h,sub_zero]
  have h := lift_independent ψ x (C r) (C_ne_zero.mpr hr) ((hC r).trans hz) (by rw [hx]; exact ha)
  have hv : trdeg K P ≤ #I + #M := by
    rw [← trdeg_add_eq K T,show trdeg T P = #M from MvPolynomial.trdeg_of_isDomain.trans (lift_id _)]
    exact add_le_add_left hd _
  have h' := h.trans hv
  have hj' : Fintype.card {l : J // l ≠ j} = Fintype.card J - 1 := by
    simpa using Fintype.card_subtype_compl (fun l : J => l = j)
  simp only [Cardinal.mk_fintype,Fintype.card_option,M,Fintype.card_prod,hj'] at h'
  have hh : Fintype.card I * Fintype.card J + 1 ≤
      Fintype.card I + Fintype.card I * (Fintype.card J - 1) := by exact_mod_cast h'
  rw [Nat.mul_sub,Nat.mul_one] at hh
  have := Nat.le_mul_of_pos_right (Fintype.card I) (Fintype.card_pos_iff.mpr ⟨j⟩)
  omega

end MO364658.Cut

namespace MO364658.Cut
open Filter Cardinal Algebra
variable {K S I J : Type} [NontriviallyNormedField K] [CharZero K] [CommRing S]
    [Algebra K S] [IsDomain S] [Fintype I] [Fintype J]

theorem avoid_boundary (g : I → S) (b : J → S) (j : J) (hj : b j = 1)
    (r : S) (hr : r ≠ 0) (hd : trdeg K S ≤ #I) :
    ∀ᶠ c in residual (I × J → K),
      ¬ ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (φ : S →ₐ[K] E),
        φ r = 0 ∧ ∀ i, φ (mix g b c i) = 0 := by
  by_contra hn
  let B := {c : I × J → K | ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (φ : S →ₐ[K] E),
    φ r = 0 ∧ ∀ i, φ (mix g b c i) = 0}
  choose E hE hA φ hφ hz using (fun c : B => c.property)
  obtain ⟨L,hL,hL',f,hf⟩ := generic_field B hn E
  apply no_generic_zero (f.comp (AlgHom.pi φ)) r hr _ g b j hj _ hf _ hd
  · rw [AlgHom.comp_apply,show AlgHom.pi φ r = 0 by ext c; exact hφ c,map_zero]
  · exact pointwise_mix g b id f φ hz

end MO364658.Cut

namespace MO364658.Cut
open MvPolynomial Tube
noncomputable section
variable {K S I J : Type} [Field K] [CommRing S] [Algebra K S]
    {v : S →ₐ[K] K} {g : I → S} (F : Frame v g)

include F in
theorem Frame.replace (t : J → S)
    (h : ∀ i, approx (eval₂Hom (algebraMap K S) t) (RingHom.ker v ^ 2) (g i))
    (x : S) : approx (eval₂Hom (algebraMap K S) t) (RingHom.ker v ^ 2) x := by
  obtain ⟨P,hP⟩ := F.spans x
  have hx : approx (eval₂Hom (algebraMap K S) t) (RingHom.ker v ^ 2)
      (eval₂Hom (algebraMap K S) g P) := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨C c,by rw [eval₂Hom_C,eval₂Hom_C,sub_self]; exact Ideal.zero_mem _⟩
    | add p q hp hq => rw [map_add]; exact approx_add _ _ hp hq
    | mul_X p i hp => rw [map_mul,eval₂Hom_X']; exact approx_mul _ _ hp (h i)
  obtain ⟨Q,hQ⟩ := hx
  exact ⟨Q,by simpa only [sub_add_sub_cancel] using Ideal.add_mem _ hP hQ⟩

include F
theorem Frame.ne (i : I) : g i ≠ 0 := by
  obtain ⟨d,hd⟩ := F.dual (fun _ => 1)
  intro he
  have h := hd i
  simp [he] at h

theorem Frame.reindex (e : J ≃ I) : Frame v (g ∘ e) := by
  refine ⟨fun i => F.zero (e i),F.replace _ (fun i => ⟨X (e.symm i),?_⟩),?_⟩
  · rw [eval₂Hom_X',Function.comp_apply,Equiv.apply_symm_apply,sub_self]; exact Ideal.zero_mem _
  intro u
  obtain ⟨d,hd⟩ := F.dual (u ∘ e.symm)
  exact ⟨d,fun i => by simp [hd]⟩

theorem Frame.congruent (t : I → S) (h : ∀ i, g i - t i ∈ RingHom.ker v ^ 2) :
    Frame v t := by
  refine ⟨?_,F.replace _ (fun i => ⟨X i,by rw [eval₂Hom_X']; exact h i⟩),?_⟩
  · intro i
    have he := RingHom.mem_ker.mp (Ideal.pow_le_self (by decide : 2 ≠ 0) (h i))
    rw [map_sub,F.zero,zero_sub,neg_eq_zero] at he
    exact he
  · intro u
    obtain ⟨d,hd⟩ := F.dual u
    refine ⟨d,fun i => ?_⟩
    have he := deriv_lower d (RingHom.ker v) 1 _ (h i)
    rw [pow_one,RingHom.mem_ker,map_sub,map_sub,hd,sub_eq_zero] at he
    exact he.symm

omit F in
def shear (t : Option I → S) (c : I → K) (i : Option I) :=
  i.elim (t none) (cut t c)

omit F in
theorem Frame.shear {t : Option I → S} (F : Frame v t) (c : I → K) :
    Frame v (Cut.shear t c) := by
  refine ⟨?_,F.replace _ ?_,?_⟩
  · rintro (_|i)
    · exact F.zero none
    · change v (t (some i) - c i • t none) = 0
      rw [map_sub,map_smul,F.zero,F.zero,smul_zero,sub_zero]
  · rintro (_|i)
    · exact ⟨X none,by rw [eval₂Hom_X',show Cut.shear t c none = t none from rfl,sub_self]; exact Ideal.zero_mem _⟩
    · refine ⟨X (some i) + C (c i) * X none,?_⟩
      rw [map_add,map_mul,eval₂Hom_X',eval₂Hom_X',eval₂Hom_C,← Algebra.smul_def]
      simp only [Cut.shear,Option.elim_some,Option.elim_none,cut,sub_add_cancel,sub_self]
      exact Ideal.zero_mem _
  · intro u
    obtain ⟨d,hd⟩ := F.dual (fun k => k.elim (u none) (fun i => u (some i) + c i * u none))
    refine ⟨d,?_⟩
    rintro (_|i)
    · exact hd none
    · change v (d (t (some i) - c i • t none)) = _
      rw [map_sub,Derivation.map_smul,map_sub,map_smul,hd,hd]
      simp

end
end MO364658.Cut

namespace MO364658.Cut
open Filter Tube
variable {K S T I : Type} [NontriviallyNormedField K] [CharZero K] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T] [Fintype I] [Algebra.Smooth K S] [Algebra.Smooth K T]
    [IsDomain S] [IsDomain T] {t : Option I → S}

theorem Jacobian.slice_smooth (F : Jacobian K t) :
    ∀ᶠ c in residual (I → K), Algebra.Smooth K (S ⧸ slice t c) := by
  let g (i : I) := t (some i)
  let b (_ : Unit) := t none
  let u : I × Unit → I := Prod.fst
  have hu : Function.Injective u := fun x y h => Prod.ext h (Subsingleton.elim _ _)
  have he (c : I → K) : mix g b (c ∘ u) = cut t c := by ext i; simp [mix,g,b,u,cut]
  have h : ∀ᶠ c in residual (I → K), Nonempty (Jacobian K (mix g b (c ∘ u))) := by
    apply bertini _ _ _ hu
    intro c E _ _ φ hz hb w hw i
    have h0 := hb ()
    change φ (t none) = 0 at h0
    rw [he] at hz hw
    have hl : Ideal.span (Set.range t) ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨(_|j),rfl⟩
      · exact h0
      have hh := hz j
      rwa [cut,map_sub,map_smul,h0,smul_zero,sub_zero] at hh
    have hh := RingHom.mem_ker.mp (hl F.unit)
    rw [map_sub,map_one,sub_eq_zero] at hh
    have hd := hw (F.d (some i))
    classical
    simpa only [cut,map_sub,Derivation.map_smul,F.diff,reduceCtorEq,Option.some.injEq,
      ↓reduceIte,smul_zero,sub_zero,apply_ite φ,← hh,map_zero,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using hd
  filter_upwards [h] with c hc
  rw [he] at hc
  exact hc.some.smooth

theorem other_smooth (u : I → T) :
    ∀ᶠ c in residual (I → K), Algebra.Smooth K (T ⧸ lineIdeal u c) := by
  let b (_ : Unit) := (1 : T)
  let ι : I × Unit → I := Prod.fst
  have hi : Function.Injective ι := fun x y h => Prod.ext h (Subsingleton.elim _ _)
  have h : ∀ᶠ c in residual (I → K), Nonempty (Jacobian K (mix u b (c ∘ ι))) := by
    apply bertini _ _ _ hi
    intro c E _ _ φ _ hb
    exact False.elim (one_ne_zero ((map_one φ).symm.trans (hb ())))
  filter_upwards [h] with c hc
  have he : mix u b (c ∘ ι) = (fun i => u i - algebraMap K T (c i)) := by
    ext i; simp [mix,b,ι,Algebra.smul_def]
  rw [he] at hc
  exact hc.some.smooth

end MO364658.Cut

namespace MO364658.Geo
open TopologicalSpace Cardinal Algebra
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {K S T : Type} [Field K]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] {D : Ample B}
    {f : B ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ B} {v : S →ₐ[K] K}

theorem chart_smooth (f : B ⟶ Spec (.of K)) [Smooth f] {U : B.Opens} (h : IsAffineOpen U) :
    letI := (Spec.preimage (h.fromSpec ≫ f)).hom.toAlgebra
    Algebra.Smooth K Γ(B,U) := by
  have hs : Smooth (Spec.map (Spec.preimage (h.fromSpec ≫ f))) := by
    rw [Spec.map_preimage]; infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs

structure Chart (f : B ⟶ Spec (.of K)) (U : B.Opens) (T : Type) [CommRing T] [Algebra K T] where
  j : T →+* B.functionField
  inj : Function.Injective j
  scalar : ∀ c : K, j (algebraMap K T c) = base f c
  mem : ∀ x, j x ∈ reg U
  surj : ∀ y ∈ reg U, ∃ x, j x = y

theorem chart (f : B ⟶ Spec (.of K)) [Smooth f] {U : B.Opens}
    (h : IsAffineOpen U) [Nonempty U] :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (_ : IsDomain T)
      (_ : Algebra.Smooth K T), Nonempty (Chart f U T) := by
  let := (Spec.preimage (h.fromSpec ≫ f)).hom.toAlgebra
  refine ⟨Γ(B,U),inferInstance,inferInstance,inferInstance,chart_smooth f h,
    ⟨(B.germToFunctionField U).hom,B.germToFunctionField_injective U,?_,fun _ => germ_mem _,fun _ h => germ_surj h⟩⟩
  intro c
  have he : Spec.preimage (h.fromSpec ≫ f) ≫ B.germToFunctionField U =
      Spec.preimage (B.fromSpecStalk (genericPoint B) ≫ f) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_preimage,← Category.assoc,Projective.generic_fromSpec]
  exact congrArg (fun g => g.hom c) he

theorem Pointed.frac (P : Pointed D f o v) (z : B.functionField) :
    ∃ a b : S, z = P.j a / P.j b := by
  have := D.domain_ne (a := 1) one_ne_zero
  have := functionField_isFractionRing_of_isAffineOpen B _ P.aff
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective Γ(B,D.domain 1) z
  obtain ⟨x,rfl⟩ := P.e.surjective a
  obtain ⟨y,rfl⟩ := P.e.surjective b
  exact ⟨x,y,h.symm⟩

theorem Pointed.dim [IsDomain S] (P : Pointed D f o v) {U : B.Opens} (Q : Chart f U T) :
    trdeg K T ≤ trdeg K S := by
  letI := (base f).toAlgebra
  letI := P.j.toAlgebra
  have : IsScalarTower K S B.functionField := IsScalarTower.of_algebraMap_eq (fun c => (P.scalar c).symm)
  have : FaithfulSMul S B.functionField := (faithfulSMul_iff_algebraMap_injective _ _).mpr P.inj
  have : IsFractionRing S B.functionField := IsFractionRing.of_field _ _ P.frac
  have : Algebra.IsAlgebraic S B.functionField := (IsFractionRing.isAlgebraic_iff' S S _).mp inferInstance
  let q : T →ₐ[K] B.functionField := { Q.j with commutes' := Q.scalar }
  have hd := trdeg_le_of_injective q Q.inj
  rwa [← trdeg_add_eq K S (A := B.functionField),trdeg_eq_zero (R := S),add_zero] at hd

theorem Ample.at_origin (D : Ample B) (o : Spec (.of K) ⟶ B) :
    ∃ E : Ample B, E.S 1 ∧ Set.range o ⊆ E.domain 1 := by
  let y := Classical.arbitrary (Spec (.of K))
  let a := D.d (o y)
  have hn : a ≠ 0 := D.nz _
  let E : Ample B :=
    { d := fun x => D.d x / a
      nz := fun x => div_ne_zero (D.nz x) hn
      sec := fun x z => by
        rw [div_div_div_cancel_right₀ hn]
        exact D.sec x z
      V := D.V
      mem := fun x z => by rw [div_div_div_cancel_right₀ hn]; exact D.mem x z
      aff := D.aff }
  refine ⟨E,fun x => ?_,?_⟩
  · change 1 / (D.d x / a) ∈ loc x
    rw [one_div,inv_div]
    exact D.sec (o y) x
  rintro _ ⟨z,rfl⟩
  rw [Subsingleton.elim z y]
  change (a/a)/1 ∈ loc (o y)
  rw [div_one,div_self hn]
  exact (loc _).one_mem

theorem Ample.pointed (D : Ample B) (f : B ⟶ Spec (.of K)) [Smooth f] [UniversallyClosed f]
    (o : Spec (.of K) ⟶ B) (ho : o ≫ f = 𝟙 _) :
    ∃ (E : Ample B) (S : Type) (_ : CommRing S) (_ : Algebra K S) (_ : IsDomain S)
      (_ : Algebra.Smooth K S) (v : S →ₐ[K] K), Nonempty (Pointed E f o v) := by
  obtain ⟨E,hE,he⟩ := D.at_origin o
  have := E.domain_ne (a := 1) one_ne_zero
  have h := E.affine f hE one_ne_zero
  let u := Spec.preimage (h.fromSpec ≫ f)
  let := u.hom.toAlgebra
  have hl : Set.range o ⊆ Set.range h.fromSpec := by rw [h.range_fromSpec]; exact he
  let w := IsOpenImmersion.lift h.fromSpec o hl
  have hw : w ≫ h.fromSpec = o := IsOpenImmersion.lift_fac _ _ _
  have hv : u ≫ Spec.preimage w = 𝟙 _ := by
    unfold u
    rw [← Spec.preimage_comp,← Category.assoc,hw,ho,Spec.preimage_id]
  let v : Γ(B,E.domain 1) →ₐ[K] K := { (Spec.preimage w).hom with
    commutes' := fun c => congrArg (fun g => g.hom c) hv }
  refine ⟨E,Γ(B,E.domain 1),inferInstance,inferInstance,inferInstance,chart_smooth f h,v,
    ⟨hE,RingEquiv.refl _,h,fun c => rfl,?_⟩⟩
  change o = Spec.map (Spec.preimage w) ≫ h.fromSpec
  rw [Spec.map_preimage,hw]

theorem Pointed.transport (P : Pointed D f o v) (E : Ample B)
    (h : E.S 1) (he : E.domain 1 = D.domain 1) :
    ∃ Q : Pointed E f o v, Q.j = P.j := by
  have ha : IsAffineOpen (E.domain 1) := he.symm ▸ P.aff
  have hh : ∃ e : S ≃+* Γ(B,E.domain 1),
      (∀ c : K, e (algebraMap K S c) = Spec.preimage (ha.fromSpec ≫ f) c) ∧
      o = Spec.map (CommRingCat.ofHom (v.toRingHom.comp e.symm.toRingHom)) ≫ ha.fromSpec ∧
      ∀ (_ : Nonempty (E.domain 1)), (B.germToFunctionField (E.domain 1)).hom.comp e.toRingHom = P.j := by
    generalize E.domain 1 = U at he ha ⊢
    subst U
    exact ⟨P.e,P.scalars,P.origin,fun _ => rfl⟩
  obtain ⟨e,hs,ho,hj⟩ := hh
  exact ⟨⟨h,e,ha,hs,ho⟩,hj (E.domain_ne one_ne_zero)⟩

end
end MO364658.Geo

namespace MO364658.Geo
open TopologicalSpace
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {K S T I J : Type} [Field K]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] {D : Ample B}
    {f : B ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ B} {v : S →ₐ[K] K}

theorem unit_loc {F : Type} [Field F] {A : Subring F} (x : A) :
    IsUnit x ↔ x.val ≠ 0 ∧ x.val⁻¹ ∈ A := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y,hy⟩
    have he : x.val*y.val = 1 := congrArg Subtype.val hy
    exact ⟨left_ne_zero_of_mul_eq_one he,(eq_inv_of_mul_eq_one_right he) ▸ y.2⟩
  · rintro ⟨hn,hy⟩
    exact ⟨⟨_,hy⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩

theorem Chart.atPoint {U : B.Opens} (Q : Chart f U T) (x : B) (hx : x ∈ U) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (φ : T →ₐ[K] L),
      ∀ a : T, φ a ≠ 0 ↔ Q.j a ≠ 0 ∧ (Q.j a)⁻¹ ∈ loc x := by
  have := local_loc x
  let L := IsLocalRing.ResidueField (loc x)
  let i := Q.j.codRestrict (loc x) (fun a => mem_reg.mp (Q.mem a) x hx)
  let u := (IsLocalRing.residue _).comp i
  let := (u.comp (algebraMap K T)).toAlgebra
  let φ : T →ₐ[K] L := { u with commutes' := fun _ => rfl }
  exact ⟨L,inferInstance,inferInstance,φ,fun a =>
    (IsLocalRing.residue_ne_zero_iff_isUnit (i a)).trans (unit_loc _)⟩

theorem Ample.domain_iff {a b : B.functionField} (D : Ample B)
    (ha : D.S a) (hn : a ≠ 0) (hb : b ≠ 0) (x : B) (hx : x ∈ D.domain a) :
    x ∈ D.domain b ↔ (b/a)⁻¹ ∈ loc x := by
  rw [inv_div]
  exact ⟨fun h => mul_ratio (D.nz x) (ha x) h,fun h => mul_ratio hn hx h⟩

theorem Ample.shift {a b : B.functionField} (D : Ample B)
    (ha : D.S a) (hb : D.S b) (x : B) (hna : a ≠ 0) (h : x ∈ D.domain a)
    (hn : ¬(b ≠ 0 ∧ x ∈ D.domain b)) : a-b ≠ 0 ∧ x ∈ D.domain (a-b) := by
  have := local_loc x
  let y : loc x := ⟨b/a,mem_reg.mp (D.ratio_reg hb) _ h⟩
  have hny : ¬IsUnit y := by
    intro hh
    obtain ⟨he,hi⟩ := (unit_loc y).mp hh
    have hn' : b ≠ 0 := fun he' => he (show b/a = 0 by rw [he',zero_div])
    exact hn ⟨hn',(D.domain_iff ha hna hn' x h).mpr hi⟩
  have hu := (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    (show IsUnit (y + (1-y)) by rw [add_sub_cancel]; exact isUnit_one)).resolve_left hny
  have he : (1-y).val = (a-b)/a := by
    change 1-b/a = _
    rw [sub_div,div_self hna]
  have hy := (unit_loc _).mp hu
  rw [he] at hy
  have hz : a-b ≠ 0 := fun he' => hy.1 (by rw [he',zero_div])
  exact ⟨hz,(D.domain_iff ha hna hz x h).mpr hy.2⟩

theorem Pointed.constant (P : Pointed D f o v) (c : K) :
    D.S (base f c) ∧ ∀ x, x ∉ D.domain 1 → ¬ (base f c ≠ 0 ∧ x ∈ D.domain (base f c)) := by
  constructor
  · intro x
    simpa only [mul_one_div] using (loc x).mul_mem (base_at f x c) (P.one x)
  · rintro x hx ⟨hn,h⟩
    exact hx (mul_ratio (a := D.d x) (c := 1) (R := loc x) hn h (by rw [div_one]; exact base_at f x c))

theorem Pointed.atInfinity (P : Pointed D f o v) (x : B) (hx : x ∉ D.domain 1) :
    ∃ a : S, v a = 0 ∧ D.S (P.j a) ∧ P.j a ≠ 0 ∧ x ∈ D.domain (P.j a) := by
  have hr : D.d x ∈ reg (D.domain 1) := by simpa using D.ratio_reg (a := 1) (D.sec x)
  obtain ⟨y,hy⟩ := P.surj hr
  obtain ⟨hs,hn⟩ := P.constant (v y)
  have h := D.shift (D.sec x) hs x (D.nz x) (by rw [D.domain_d]; exact D.self x) (hn x hx)
  refine ⟨y-algebraMap K S (v y),by simp,?_⟩
  rw [map_sub,hy,P.scalar]
  exact ⟨fun z => by rw [sub_div]; exact (loc z).sub_mem (D.sec x z) (hs z),h⟩

end
end MO364658.Geo

namespace MO364658.Geo.Pointed
open Filter TopologicalSpace
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] [CompactSpace B] {K S I J : Type} [Field K]
    [CommRing S] [Algebra K S] {D : Ample B} {f : B ⟶ Spec (.of K)}
    {o : Spec (.of K) ⟶ B} {v : S →ₐ[K] K} (P : Pointed D f o v)

theorem initial_cover :
    ∃ (J : Type) (_ : Fintype J) (b : J → S), (∀ i, v (b i) = 0) ∧ P.Cover b := by
  classical
  let Z := (D.domain 1 : Set B)ᶜ
  choose a ha hb hc hd using (fun x : Z => P.atInfinity x x.2)
  have hZ : IsCompact Z := (D.domain 1).isOpen.isClosed_compl.isCompact
  obtain ⟨s,hs⟩ := hZ.elim_finite_subcover (fun i => (D.domain (P.j (a i)) : Set B))
    (fun i => (D.domain _).isOpen) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hd _⟩)
  refine ⟨s,inferInstance,fun i => a i,fun i => ha _,fun i => hb _,fun i => hc _,?_⟩
  intro x hx
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨⟨i,hi⟩,h⟩

theorem bounded_all [Finite I] (g : I → S) :
    ∀ᶠ n in atTop, ∀ i, g i ∈ P.L n := by
  apply eventually_all.mpr
  intro i
  obtain ⟨m,hm⟩ := P.exhaust (g i)
  exact (eventually_ge_atTop m).mono (fun _ h => P.mono h hm)

structure Perturb (g : I → S) (b : J → S) : Prop where
  init : ∀ i, D.S (P.j (g i))
  sec : ∀ j, D.S (P.j (b j))
  ideal : Ideal.span (Set.range b) = RingHom.ker v ^ 2
  all : ∀ x : B, x ∉ D.domain 1 → ∃ j, P.j (b j) ≠ 0 ∧ x ∈ D.domain (P.j (b j))

include P in
theorem perturbations [Finite I] [Algebra.FiniteType K S] (g : I → S) :
    ∃ (E : Ample B) (Q : Pointed E f o v) (J : Type) (_ : Fintype J) (b : J → S),
      Q.Perturb g b := by
  classical
  have := Algebra.FiniteType.isNoetherianRing K S
  obtain ⟨J,hJ,a,hv,C⟩ := P.initial_cover
  obtain ⟨s,hs⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker v ^ 2)
  obtain ⟨n,hn,hg,hb⟩ := ((eventually_ge_atTop 2).and
    ((P.bounded_all g).and (P.bounded_all (fun x : s => x.val)))).exists
  have h : n ≠ 0 := by omega
  let E := D.power n h
  have he : E.domain 1 = D.domain 1 := by simpa using D.domain_power h P.one one_ne_zero
  obtain ⟨Q,hq⟩ := P.transport E (by simpa only [one_pow] using
    (show E.S (1^n) from Ample.bounded.pow P.one n)) he
  let b : J ⊕ s → S := Sum.elim (fun j => a j ^ n) Subtype.val
  refine ⟨E,Q,_,inferInstance,b,?_,?_,?_,?_⟩
  · intro i; rw [hq]; exact hg i
  · rintro (j|j)
    · change E.S (Q.j (a j ^ n))
      rw [hq,map_pow]
      exact Ample.bounded.pow (C.sec j) n
    · rw [hq]; exact hb j
  · refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨(j|j),rfl⟩
      · exact Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow (show a j ∈ RingHom.ker v from hv j) _)
      · exact hs ▸ (Submodule.subset_span j.2 : j.val ∈ Submodule.span S (s : Set S))
    · rw [← hs]
      apply Submodule.span_le.mpr
      intro x hx
      exact Ideal.subset_span ⟨Sum.inr ⟨x,hx⟩,rfl⟩
  · intro x hx
    rw [he] at hx
    obtain ⟨j,hj⟩ := C.all x hx
    refine ⟨Sum.inl j,?_⟩
    change Q.j (a j ^ n) ≠ 0 ∧ x ∈ E.domain (Q.j (a j ^ n))
    rw [hq,map_pow,D.domain_power h (C.sec j) (C.nz j)]
    exact ⟨pow_ne_zero n (C.nz j),hj⟩

end
end MO364658.Geo.Pointed

namespace MO364658.Geo.Pointed
open Cut Filter Cardinal Algebra
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {K S I J : Type} [NontriviallyNormedField K] [CharZero K]
    [CommRing S] [Algebra K S] {D : Ample B} {f : B ⟶ Spec (.of K)}
    {o : Spec (.of K) ⟶ B} {v : S →ₐ[K] K} {P : Pointed D f o v}
    {g : I → S} {b : J → S} [Fintype J] (H : P.Perturb g b) (F : Frame v g)

theorem map_mix {T L : Type} [CommRing T] [Algebra K T] [Field L]
    (p : S →+* L) (q : T →+* L)
    (h : ∀ a : K, q (algebraMap K T a) = p (algebraMap K S a)) (r : L)
    (g' : I → T) (b' : J → T) (hg : ∀ i, q (g' i) = p (g i) / r)
    (hb : ∀ j, q (b' j) = p (b j) / r) (c : I × J → K) (i : I) :
    q (mix g' b' c i) = p (mix g b c i) / r := by
  simp only [mix,map_sub,map_sum,hg,Algebra.smul_def,map_mul,h,hb,sub_div,
    Finset.sum_div,mul_div_assoc]

include H in
theorem Perturb.mixed (c : I × J → K) (i : I) : D.S (P.j (mix g b c i)) := by
  intro x
  simp only [mix,map_sub,map_sum,Algebra.smul_def,map_mul,P.scalar,sub_div,
    Finset.sum_div,mul_div_assoc]
  refine (loc x).sub_mem (H.init i x) ((loc x).sum_mem fun j _ => ?_)
  exact (loc x).mul_mem (base_at _ _ _) (H.sec j x)

include H F in
theorem Perturb.frame (c : I × J → K) : Frame v (mix g b c) := by
  apply F.congruent
  intro i
  rw [mix,sub_sub_cancel,← H.ideal]
  apply Ideal.sum_mem
  intro j _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

variable [Fintype I] [IsDomain S] [Algebra.Smooth K S]

include H F in
theorem Perturb.smooth :
    ∀ᶠ c in residual (I × J → K), Nonempty (Jacobian K (mix g b c)) := by
  apply bertini (index := id) g b Function.injective_id
  intro c L _ _ φ _ hb
  have hl : RingHom.ker v ^ 2 ≤ RingHom.ker φ := by
    rw [← H.ideal]
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hb j
  apply (H.frame F c).indep
  intro x
  have he := RingHom.mem_ker.mp (hl (Ideal.pow_mem_pow
    (show x - algebraMap K S (v x) ∈ RingHom.ker v by rw [RingHom.mem_ker]; simp) 2))
  rw [map_pow,map_sub,φ.commutes] at he
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)

variable [Smooth f] [UniversallyClosed f]
include H F in
set_option maxHeartbeats 1200000 in
theorem Perturb.local_cover (j : J) (hj : P.j (b j) ≠ 0) :
    ∀ᶠ c in residual (I × J → K), ∀ x : B, x ∉ D.domain 1 → x ∈ D.domain (P.j (b j)) →
      ∃ i, x ∈ D.domain (P.j (mix g b c i)) := by
  have := D.domain_ne hj
  obtain ⟨T,hT,hKT,hdom,hsm,⟨Q⟩⟩ := chart f (D.affine f (H.sec j) hj)
  obtain ⟨r,hr⟩ := Q.surj _ (D.ratio_reg P.one)
  choose a ha using fun i => Q.surj _ (D.ratio_reg (H.init i))
  choose e he using fun l => Q.surj _ (D.ratio_reg (H.sec l))
  have h1 : e j = 1 := Q.inj (by rw [he,div_self hj,map_one])
  have hn : r ≠ 0 := fun h => (div_ne_zero one_ne_zero hj) (by rw [← hr,h,map_zero])
  filter_upwards [avoid_boundary a e j h1 r hn ((P.dim Q).trans F.dim)] with c hc x hx hx'
  obtain ⟨L,hL,hKL,φ,hφ⟩ := Q.atPoint x hx'
  by_contra! h
  apply hc
  refine ⟨L,hL,hKL,φ,?_,?_⟩
  · by_contra h0
    have hne := ((hφ r).mp h0).2
    rw [hr] at hne
    exact hx ((D.domain_iff (H.sec j) hj one_ne_zero x hx').mpr hne)
  · intro i
    by_contra h0
    have hne := ((hφ _).mp h0).2
    rw [map_mix P.j Q.j (fun z => (Q.scalar z).trans (P.scalar z).symm) _ a e ha he] at hne
    have hgi : P.j (mix g b c i) ≠ 0 :=
      (map_ne_zero_iff _ P.inj).mpr ((H.frame F c).ne i)
    exact h i ((D.domain_iff (H.sec j) hj hgi x hx').mpr hne)

include H F in
theorem Perturb.covers :
    ∀ᶠ c in residual (I × J → K), P.Cover (mix g b c) := by
  have hl := eventually_all.mpr (fun j : {j // P.j (b j) ≠ 0} => H.local_cover F j j.2)
  filter_upwards [hl] with c hc
  refine ⟨H.mixed c,fun i => (map_ne_zero_iff _ P.inj).mpr ((H.frame F c).ne i),?_⟩
  intro x hx
  obtain ⟨j,hj,hx'⟩ := H.all x hx
  exact hc ⟨j,hj⟩ x hx hx'

end
end MO364658.Geo.Pointed

namespace MO364658.Cut
open Filter
variable {K S I J : Type} [Field K] [CommRing S] [Algebra K S] {t : I → S}

def Jacobian.reindex (F : Jacobian K t) (e : J ≃ I) : Jacobian K (t ∘ e) where
  d j := F.d (e j)
  H := F.H
  diff i j := by
    rw [Function.comp_apply,F.diff]
    split_ifs with h h' h'
    · rfl
    · exact (h' (e.injective h)).elim
    · exact (h (congrArg e h')).elim
    · rfl
  unit := by rw [Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]; exact F.unit

end MO364658.Cut

namespace MO364658.Geo.Pointed
open Cut Filter
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {K S I : Type} [NontriviallyNormedField K] [CharZero K]
    [CommRing S] [Algebra K S] {D : Ample B} {f : B ⟶ Spec (.of K)}
    {o : Spec (.of K) ⟶ B} {v : S →ₐ[K] K} (P : Pointed D f o v)
    [Smooth f] [UniversallyClosed f]

include P in
theorem boundary_nonempty (h : ¬ IsAffine B) : ∃ x : B, x ∉ D.domain 1 := by
  by_contra! hn
  have he : D.domain 1 = ⊤ := top_unique (fun x _ => hn x)
  have : IsAffine (⊤ : B.Opens).toScheme := he ▸ P.aff
  exact h (IsAffine.of_isIso B.topIso.inv)

include P in
set_option maxHeartbeats 800000 in
theorem project [CompleteSpace K] [IsDomain S] [Algebra.Smooth K S] (h : ¬ IsAffine B) :
    ∃ (E : Ample B) (Q : Pointed E f o v) (I : Type) (_ : Fintype I) (t : Option I → S),
      Frame v t ∧ Q.Cover t ∧ Nonempty (Jacobian K t) := by
  classical
  have : CompactSpace B := compactSpace_of_universallyClosed f
  obtain ⟨I,hI,g,F⟩ := frame v
  obtain ⟨E,Q,J,hJ,b,H⟩ := P.perturbations g
  obtain ⟨c,C,⟨M⟩⟩ := (dense_of_mem_residual ((H.covers F).and (H.smooth F))).nonempty
  obtain ⟨x,hx⟩ := Q.boundary_nonempty h
  obtain ⟨i,_⟩ := C.all x hx
  let e := Equiv.optionSubtypeNe i
  refine ⟨E,Q,{l // l ≠ i},inferInstance,_,(H.frame F c).reindex e,
    ⟨fun j => C.sec (e j),fun j => C.nz (e j),?_⟩,⟨M.reindex e⟩⟩
  intro y hy
  obtain ⟨k,hk⟩ := C.all y hy
  exact ⟨e.symm k,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hk⟩

variable {P} {t : Option I → S} (C : P.Cover t)

include C in
theorem second :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (_ : IsDomain T) (_ : Algebra.Smooth K T),
      Nonempty (Second P t T) := by
  have := D.domain_ne (C.nz none)
  obtain ⟨T,hT,hKT,hdom,hsm,⟨Q⟩⟩ := chart f (D.affine f (C.sec none) (C.nz none))
  obtain ⟨r,hr⟩ := Q.surj _ (D.ratio_reg P.one)
  choose u hu using fun i => Q.surj _ (D.ratio_reg (C.sec (some i)))
  rw [one_div] at hr
  exact ⟨T,hT,hKT,hdom,hsm,⟨Q.j,Q.inj,Q.scalar,Q.mem,Q.surj,r,hr,u,hu⟩⟩

include C in
theorem Cover.shear (c : I → K) (F : Frame v t) : P.Cover (Cut.shear t c) := by
  let b (i : I) := P.j (c i • t none)
  have hb (i : I) : D.S (b i) := by
    intro x
    unfold b
    rw [Algebra.smul_def,map_mul,P.scalar,mul_div_assoc]
    exact (loc x).mul_mem (base_at f x _) (C.sec none x)
  refine ⟨?_,fun i => (map_ne_zero_iff _ P.inj).mpr ((F.shear c).ne i),?_⟩
  · rintro (_|i)
    · exact C.sec none
    intro x
    change P.j (t (some i) - c i • t none) / D.d x ∈ loc x
    rw [map_sub,sub_div]
    exact (loc x).sub_mem (C.sec _ _) (hb i x)
  intro x hx
  by_cases hh : x ∈ D.domain (P.j (t none))
  · exact ⟨none,hh⟩
  obtain ⟨(_|i),hi⟩ := C.all x hx
  · exact (hh hi).elim
  have hn : ¬ (b i ≠ 0 ∧ x ∈ D.domain (b i)) := by
    rintro ⟨h₁,h₂⟩
    apply hh
    refine mul_ratio (a := D.d x) (c := P.j (t none)) (R := loc x) h₁ h₂ ?_
    unfold b
    rw [Algebra.smul_def,map_mul,P.scalar,mul_div_cancel_right₀ _ (C.nz none)]
    exact base_at f x _
  refine ⟨some i,?_⟩
  change x ∈ D.domain (P.j (t (some i) - c i • t none))
  rw [map_sub]
  exact (D.shift (C.sec _) (hb i) x (C.nz _) hi hn).2

end
end MO364658.Geo.Pointed

namespace MO364658.Geo.Second
open Cut
noncomputable section
variable {B : Scheme.{0}} [IsIntegral B] {K S I T : Type} [Field K]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] {D : Ample B}
    {f : B ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ B} {v : S →ₐ[K] K}
    {P : Pointed D f o v} {t : Option I → S}

def shear (Q : Second P t T) (C : P.Cover t) (c : I → K) : Second P (Cut.shear t c) T where
  j := Q.j
  inj := Q.inj
  scalar := Q.scalar
  mem := Q.mem
  surj := Q.surj
  r := Q.r
  ir := Q.ir
  u i := Q.u i - algebraMap K T (c i)
  iu i := by
    change Q.j _ = P.j (t (some i)-c i • t none) / P.j (t none)
    rw [map_sub,Q.iu,Q.scalar,map_sub,sub_div,Algebra.smul_def,map_mul,P.scalar,
      mul_div_cancel_right₀ _ (C.nz none)]

end
end MO364658.Geo.Second

namespace MO364658.Geo
open Cut Filter
variable {B : Scheme.{0}} [IsIntegral B] [CompactSpace B] {K S I T : Type}
    [NontriviallyNormedField K] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] {D : Ample B}
    {f : B ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ B} {v : S →ₐ[K] K}
    {P : Pointed D f o v} {t : Option I → S}

theorem second_domain [Fintype I] (C : P.Cover t) (Q : Second P t T) (F : Frame v t)
    (M : Jacobian K t) (c : I → K) (C' : P.Cover (Cut.shear t c))
    (hpr : (slice t c).IsPrime)
    (hr : ∀ y, Q.r * y ∈ lineIdeal Q.u c → y ∈ lineIdeal Q.u c) :
    IsDomain (T ⧸ lineIdeal Q.u c) := by
  let L := FractionRing (S ⧸ slice t c)
  let ι : (S ⧸ slice t c) →ₐ[K] L := IsScalarTower.toAlgHom K _ _
  let φ := ι.comp (Ideal.Quotient.mkₐ K (slice t c))
  have hk : RingHom.ker φ = slice t c := by
    ext x
    change ι (Ideal.Quotient.mk (slice t c) x) = 0 ↔ _
    rw [map_eq_zero_iff ι (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
  have hn : φ (t none) ≠ 0 := by
    intro h
    have he := ray_jet M c F.zero 1 _ (hk.le (RingHom.mem_ker.mpr h))
    rw [jet_succ,jet_zero,ray,M.first F.zero] at he
    exact one_ne_zero he
  obtain ⟨ψ,hψ,_⟩ := (Q.shear C c).opposite C' φ hn hk hr
  change RingHom.ker ψ = lineIdeal Q.u c at hψ
  have h : (lineIdeal Q.u c).IsPrime := hψ ▸ (RingHom.ker_isPrime ψ)
  exact Ideal.Quotient.isDomain _

end MO364658.Geo

namespace MO364658.Geo
open Filter Cut Tube
variable {B : Scheme.{0}} [IsIntegral B] {p : ℕ} [Fact p.Prime]
    {f : B ⟶ Spec (.of ℚ_[p])} {o : Spec (.of ℚ_[p]) ⟶ B}
    [IsProper f] [Smooth f] [GeometricallyIntegral f]

theorem normal_algebra (K S : Type) [Field K] [CommRing S] [IsDomain S] [Algebra K S]
    [Algebra.Smooth K S] : IsIntegrallyClosed S := by
  let u := Spec.map (CommRingCat.ofHom (algebraMap K S))
  have : Smooth u := by
    rw [show u = Spec.map (CommRingCat.ofHom (algebraMap K S)) from rfl,
      HasRingHomProperty.Spec_iff (P := @Smooth),CommRingCat.hom_ofHom,RingHom.smooth_algebraMap]
    infer_instance
  have := normal_of_smooth u (isAffineOpen_top _)
  exact IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv

set_option maxHeartbeats 1600000 in
theorem projective_model (D : Ample B) (ho : o ≫ f = 𝟙 _) : HasModel f o := by
  classical
  by_cases h : IsAffine B
  · exact affine_model f o ho
  have : CompactSpace B := compactSpace_of_universallyClosed f
  obtain ⟨E,S,hS,hKS,hdom,hsm,v,⟨P⟩⟩ := D.pointed f o ho
  obtain ⟨D',P',I,hI,t,F,C,⟨M⟩⟩ := P.project h
  obtain ⟨T,hT,hKT,hdom',hsm',⟨Q⟩⟩ := Pointed.second C
  have hnr : Q.r ≠ 0 := fun he => (inv_ne_zero (C.nz none)) (by rw [← Q.ir,he,map_zero])
  have h1 := slice_prime M v F.zero F.spans
  have h2 := M.slice_smooth
  have h3 := line_regular (K := ℚ_[p]) Q.u hnr
  have h4 := other_smooth (K := ℚ_[p]) Q.u
  obtain ⟨c,hpr,hs,hr,hs'⟩ :=
    (dense_of_mem_residual (h1.and (h2.and (h3.and h4)))).nonempty
  have C' := C.shear c F
  have F' := F.shear c
  have := second_domain C Q F M c C' hpr hr
  have : IsDomain (S ⧸ Ideal.span (Set.range fun i => Cut.shear t c (some i))) := Ideal.Quotient.isDomain (slice t c)
  have : IsIntegrallyClosed (S ⧸ Ideal.span (Set.range fun i => Cut.shear t c (some i))) := normal_algebra ℚ_[p] (S ⧸ slice t c)
  have : IsIntegrallyClosed (T ⧸ Ideal.span (Set.range (Q.shear C c).u)) := normal_algebra ℚ_[p] (T ⧸ lineIdeal Q.u c)
  exact model_of_slice P' C' (Q.shear C c) ho F'.zero (params_of_der F'.zero F'.dual) F'.spans hr

end MO364658.Geo

namespace MO364658.Points
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {I B : Type} [CommRing B] [IsDomain B]

theorem padic_approx (u : MvPolynomial I ℤ_[p] →+* B)
    (hs : ∀ x, ∃ a, (p : B) ∣ x-u a) (n : ℕ) (x : B) :
    ∃ a, (p : B)^n ∣ x-u a := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨a,y,hy⟩ := hs x
    obtain ⟨b,z,hz⟩ := ih y
    refine ⟨a+p*b,z,?_⟩
    rw [map_add,map_mul,map_natCast,← sub_sub,hy,← mul_sub,hz,pow_succ',mul_assoc]

theorem lift_order (u : MvPolynomial I ℤ_[p] →+* B) (hp : (p : B) ≠ 0)
    (hs : ∀ x, ∃ a, (p : B) ∣ x-u a)
    (hi : ∀ a, (p : B) ∣ u a → (p : MvPolynomial I ℤ_[p]) ∣ a)
    (v : I → ℤ_[p]) : ∃ f : B →+* ℤ_[p], f.comp u = eval v := by
  have hdiv : ∀ (n : ℕ) a, (p : B)^n ∣ u a → (p : MvPolynomial I ℤ_[p])^n ∣ a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro a ha
      obtain ⟨b,rfl⟩ := hi a (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) ha)
      rw [map_mul,map_natCast,pow_succ',mul_dvd_mul_iff_left hp] at ha
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih b ha)
  let J := IsLocalRing.maximalIdeal ℤ_[p]
  let g (n : ℕ) := (Ideal.Quotient.mk (J^n)).comp (eval v)
  have h (n : ℕ) (a b) (hab : (p : B)^n ∣ u a - u b) : g n a = g n b := by
    rw [← map_sub] at hab
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub,show J = _ from PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    simpa only [map_pow,map_natCast] using map_dvd (eval v) (hdiv n _ hab)
  choose a ha using padic_approx u hs
  have h' (n : ℕ) (x : B) (b) (hb : (p : B)^n ∣ x-u b) :
      g n (a n x) = g n b := by
    apply h
    rw [show u (a n x) - u b = (x-u b)-(x-u (a n x)) by ring]
    exact dvd_sub hb (ha n x)
  let f (n : ℕ) : B →+* ℤ_[p] ⧸ J^n :=
    { toFun := fun x => g n (a n x)
      map_zero' := (h' _ _ 0 (by simp)).trans (map_zero _)
      map_one' := (h' _ _ 1 (by simp)).trans (map_one _)
      map_add' := by
        intro x y
        refine (h' _ _ (a n x + a n y) ?_).trans (map_add _ _ _)
        rw [map_add,add_sub_add_comm]
        exact dvd_add (ha n x) (ha n y)
      map_mul' := by
        intro x y
        refine (h' _ _ (a n x * a n y) ?_).trans (map_mul _ _ _)
        rw [map_mul,show x*y-u (a n x)*u (a n y) =
          x*(y-u (a n y))+(x-u (a n x))*u (a n y) by ring]
        exact dvd_add (dvd_mul_of_dvd_right (ha n y) _) (dvd_mul_of_dvd_left (ha n x) _) }
  have hc : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow J hle).comp (f n) = f m := by
    intro m n hle
    apply RingHom.ext
    intro x
    exact (h' m _ _ (dvd_trans (pow_dvd_pow _ hle) (ha n x))).symm
  refine ⟨IsAdicComplete.liftRingHom J f hc,?_⟩
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' J
  intro n x
  rw [RingHom.comp_apply,IsAdicComplete.mk_liftRingHom]
  exact h' n (u x) x (by simp)

end MO364658.Points

namespace MO364658.Points
open Tube Filter MvPolynomial
variable {p : ℕ} [Fact p.Prime] {S I J : Type} [CommRing S] [Algebra ℚ_[p] S] [IsDomain S]

theorem extend_eval {B : Subring S} (hb : DenseAt p B) (hc : ∀ c, coeffs p S c ∈ B)
    (f : B →+* ℤ_[p]) (hf : ∀ c, f ⟨coeffs p S c,hc c⟩ = c) :
    ∃ g : S →ₐ[ℚ_[p]] ℚ_[p], ∀ x : B, g x = algebraMap ℤ_[p] ℚ_[p] (f x) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have : IsLocalization.Away (p : B) S := by
    apply IsLocalization.Away.mk
    · simpa using (isUnit_iff_ne_zero.mpr hp).map (algebraMap ℚ_[p] S)
    · intro x
      obtain ⟨n,hn⟩ := hb x
      refine ⟨n,⟨_,hn⟩,?_⟩
      rw [map_natCast,mul_comm]
      rfl
    · intro a b h
      exact ⟨0,by rw [show a=b from Subtype.ext h]⟩
  let v := (algebraMap ℤ_[p] ℚ_[p]).comp f
  have hu : IsUnit (v p) := by rw [map_natCast]; exact isUnit_iff_ne_zero.mpr hp
  let w : S →+* ℚ_[p] := IsLocalization.Away.lift (p : B) hu
  have hw (a : B) : w a = v a := IsLocalization.Away.lift_eq (p : B) (S := S) hu a
  have he : w.comp (algebraMap ℚ_[p] S) = RingHom.id ℚ_[p] := by
    have := padic_isLocalizationAway p
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
    apply RingHom.ext
    intro a
    change w ((⟨coeffs p S a,hc a⟩ : B) : S) = algebraMap ℤ_[p] ℚ_[p] a
    rw [hw,RingHom.comp_apply,hf]
  exact ⟨{w with commutes' := fun x => RingHom.congr_fun he x},hw⟩

theorem eval_ball [Finite J] (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (t : I → S) (z : J → S)
    (ht : ∀ i, ev (t i) = 0) (hz : ∀ j, z j ∈ RingHom.ker ev ^ 2)
    (hpar : Parameters ev.toRingHom t)
    (hden : DenseAt p (generated (coeffs p S) t z)) :
    ∃ m : ℕ, ∀ v : I → ℤ_[p], ∃ f : S →ₐ[ℚ_[p]] ℚ_[p],
      ∀ i, f (t i) = (p : ℚ_[p])^m * algebraMap ℤ_[p] ℚ_[p] (v i) := by
  obtain ⟨m,h⟩ := (raised_poly ev t z ht hz hpar hden).exists
  let e : I → ℕ := fun _ => m
  obtain ⟨φ,hs,hk,hu⟩ := h e (fun _ => le_rfl)
  let B := raised p t z m e
  let u := raisedMap p t z m e
  have hd (x : B) : (p : B) ∣ x ↔ φ x = 0 := by
    rw [← Ideal.mem_span_singleton,← hk,RingHom.mem_ker]
  have hp : (p : B) ≠ 0 := by
    intro h0
    have hh := congrArg (ev.toRingHom.comp B.subtype) h0
    rw [map_natCast,map_zero] at hh
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hh
  have ha (x : B) : ∃ a, (p : B) ∣ x-u a := by
    obtain ⟨a,ha⟩ := MvPolynomial.map_surjective PadicInt.toZMod
      (ZMod.ringHom_surjective _) (φ x)
    exact ⟨a,(hd _).mpr (by rw [map_sub,show φ (u a) = φ x from (RingHom.congr_fun hu a).trans ha,sub_self])⟩
  have hi (a) (h : (p : B) ∣ u a) : (p : MvPolynomial I ℤ_[p]) ∣ a :=
    (Projective.poly_dvd_iff _).mpr ((RingHom.congr_fun hu a).symm.trans ((hd _).mp h))
  have hB : DenseAt p B := fun x => by
    obtain ⟨n,hn⟩ := hden x
    exact ⟨n,generated_le_raised p t z m e hn⟩
  refine ⟨m,fun v => ?_⟩
  obtain ⟨f,hf⟩ := lift_order u hp ha hi v
  have he : B.subtype.comp u = eval₂Hom (coeffs p S) (fun i => divide p (e i) (t i)) :=
    gen_comp _ _ _
  have hc (a : ℤ_[p]) : f ⟨coeffs p S a,mem_gen.1 a⟩ = a := by
    have h1 := RingHom.congr_fun he (C a)
    rw [eval₂Hom_C] at h1
    have hh := RingHom.congr_fun hf (C a)
    rw [RingHom.comp_apply,eval_C] at hh
    exact (congrArg f (Subtype.ext h1.symm)).trans hh
  obtain ⟨g,hg⟩ := extend_eval hB mem_gen.1 f hc
  refine ⟨g,fun i => ?_⟩
  have hh := RingHom.congr_fun hf (X i)
  rw [RingHom.comp_apply,eval_X] at hh
  have h1 := RingHom.congr_fun he (X i)
  rw [RingHom.comp_apply,eval₂Hom_X'] at h1
  have h2 : (u (X i)).val = divide p m (t i) := h1
  rw [← mul_divide (p := p) m (t i),map_mul,map_pow,map_natCast,← hh,← hg,h2]

end MO364658.Points

namespace MO364658.Points
open MvPolynomial Tube Cut Cardinal
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra ℚ_[p] S] [IsDomain S]
  [Algebra.Smooth ℚ_[p] S]

theorem dense (ev : S →ₐ[ℚ_[p]] ℚ_[p]) (x : S) (hx : x ≠ 0) :
    ∃ f : S →ₐ[ℚ_[p]] ℚ_[p], f x ≠ 0 := by
  classical
  obtain ⟨I,hI,t,F⟩ := frame ev
  have ht := params_of_der F.zero F.dual
  have hi : AlgebraicIndependent ℚ_[p] t := by
    apply (injective_iff_map_eq_zero (aeval (R := ℚ_[p]) t)).mpr
    intro P hP
    apply MvPolynomial.ext
    intro d
    have h := ht (d.sum (fun _ n => n)+1) P
      (by change aeval t P ∈ _; rw [hP]; exact Ideal.zero_mem _)
    rw [coeff_zero]
    exact (mem_pow_idealOfVars_iff' _ _).mp h d (Nat.lt_succ_self _)
  have ha : IsAlgebraic (Algebra.adjoin ℚ_[p] (Set.range t)) x := by
    by_contra h
    have he := AlgebraicIndependent.option_iff.mpr ⟨hi,show Transcendental
      (Algebra.adjoin ℚ_[p] (Set.range t)) x from h⟩
    have hh := he.cardinalMk_le_trdeg.trans F.dim
    simp [Cardinal.mk_fintype] at hh
  obtain ⟨r,hr,y,hy⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx)
  have hr' : r.val ∈ (aeval (R := ℚ_[p]) t).range := by rw [aeval_range]; exact r.property
  obtain ⟨a,ha⟩ := hr'
  have hn : a ≠ 0 := by
    intro h
    apply hr
    apply Subtype.ext
    exact ha.symm.trans (by rw [h,map_zero]; rfl)
  obtain ⟨s,z,hz,hd⟩ := dense_generators ev t F.spans
  obtain ⟨m,hm⟩ := eval_ball ev t z F.zero hz ht hd
  let b (u : ℤ_[p]) := (p : ℚ_[p])^m * algebraMap ℤ_[p] ℚ_[p] u
  have hb : Function.Injective b := fun _ _ h => IsFractionRing.injective ℤ_[p] ℚ_[p]
    (mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) h)
  by_contra! h
  apply hn
  apply MvPolynomial.funext_set (fun _ => Set.range b) (fun _ => Set.infinite_range_of_injective hb)
  intro w hw
  choose u hu using fun i => hw i (Set.mem_univ _)
  obtain ⟨f,hf⟩ := hm u
  have he : (fun i => f (t i)) = w := funext fun i => (hf i).trans (hu i)
  have hh := congrArg f (ha.trans (show r.val = _ from hy))
  change f (aeval t a) = f (x*y) at hh
  rw [comp_aeval_apply,map_mul,h f,zero_mul,he,aeval_eq_eval] at hh
  exact hh.trans (map_zero _).symm

end MO364658.Points

namespace MO364658.Trans
open Polynomial

theorem gauss_line {F : Type} [Field F] (A : Subring F) (hA : ∀ x : F, IsIntegral A x → x ∈ A)
    (g r : F[X]) (hq : ∀ n, (g*r).coeff n ∈ A) (h0 : (g*r).eval 0 ≠ 0)
    (hi : ((g*r).eval 0)⁻¹ ∈ A) : g.eval 1 / g.eval 0 ∈ A := by
  classical
  have hg0 : g.eval 0 ≠ 0 := fun h => h0 (by rw [eval_mul,h,zero_mul])
  have hm (f : F[X]) (hf : f.eval 0 ≠ 0) : f.reverse.leadingCoeff = f.eval 0 := by
    rw [reverse_leadingCoeff,trailingCoeff,natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_zero_eq_eval_zero])),
      coeff_zero_eq_eval_zero]
  have h1 (f : F[X]) : f.reverse.eval 1 = f.eval 1 := by
    have := invertibleOne (α := F)
    have h := eval₂_reverse_mul_pow (RingHom.id F) 1 f
    simpa using h
  let c := (g*r).eval 0
  let q := C c⁻¹ * (g*r).reverse
  have hqm : q.Monic := by
    change q.leadingCoeff = 1
    rw [leadingCoeff_mul,leadingCoeff_C,hm _ h0,inv_mul_cancel₀ h0]
  have hqA : ∀ n, q.coeff n ∈ A := by
    intro n
    rw [coeff_C_mul,coeff_reverse]
    exact A.mul_mem hi (hq _)
  have hl : q ∈ Polynomial.lifts A.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_,hqA n⟩,rfl⟩
  obtain ⟨Q,hQ,_,hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hqm
  let G := C (g.eval 0)⁻¹ * g.reverse
  have hGm : G.Monic := by
    change G.leadingCoeff = 1
    rw [leadingCoeff_mul,leadingCoeff_C,hm _ hg0,inv_mul_cancel₀ hg0]
  have hd : G ∣ q := by
    refine ⟨C (g.eval 0) * C c⁻¹ * r.reverse,?_⟩
    have hh : C (g.eval 0)⁻¹ * C (g.eval 0) = (1 : F[X]) := by
      rw [← C_mul,inv_mul_cancel₀ hg0,C_1]
    calc q = (C (g.eval 0)⁻¹ * C (g.eval 0)) * (C c⁻¹ * (g.reverse*r.reverse)) := by
            rw [hh,one_mul,← reverse_mul_of_domain]
      _ = _ := by ring
  have hcoeff : ∀ n, G.coeff n ∈ A := by
    intro n
    have h := integralClosure.mem_lifts_of_monic_of_dvd_map (R := A) F hQm hGm (by rwa [show algebraMap A F = A.subtype from rfl,hQ])
    rw [Polynomial.lifts_iff_coeff_lifts] at h
    obtain ⟨y,hy⟩ := h n
    rw [← hy]
    exact hA _ y.2
  have he : G.eval 1 = g.eval 1 / g.eval 0 := by
    rw [eval_mul,eval_C,h1,div_eq_mul_inv,mul_comm]
  rw [← he,eval_eq_sum_range]
  exact A.sum_mem fun n _ => by rw [one_pow,mul_one]; exact hcoeff n

end MO364658.Trans

namespace MO364658.Trans
open MvPolynomial
noncomputable section

variable {F K I : Type} [Field F] [Field K] [Algebra K F]

def line (t₀ t : I → K) : MvPolynomial I F →+* Polynomial F :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (algebraMap K F (t₀ i)) +
    Polynomial.X * Polynomial.C (algebraMap K F (t i - t₀ i)))

def at_ (t : I → K) : MvPolynomial I F →+* F := eval (fun i => algebraMap K F (t i))

theorem line_zero (t₀ t : I → K) (a : MvPolynomial I F) : (line t₀ t a).eval 0 = at_ t₀ a := by
  have h : (Polynomial.evalRingHom 0).comp (line t₀ t) = at_ (F := F) t₀ := by
    apply ringHom_ext
    · intro c; simp [line,at_]
    · intro i; simp [line,at_]
  exact RingHom.congr_fun h a

theorem line_one (t₀ t : I → K) (a : MvPolynomial I F) : (line t₀ t a).eval 1 = at_ t a := by
  have h : (Polynomial.evalRingHom 1).comp (line t₀ t) = at_ (F := F) t := by
    apply ringHom_ext
    · intro c; simp [line,at_]
    · intro i; simp [line,at_]
  exact RingHom.congr_fun h a

theorem line_coeff (A : Subring F) (hk : ∀ c : K, algebraMap K F c ∈ A) (t₀ t : I → K)
    (a : MvPolynomial I F) (ha : ∀ m, coeff m a ∈ A) (n : ℕ) : (line t₀ t a).coeff n ∈ A := by
  have h : ∀ b : MvPolynomial I A, ∀ n, (line t₀ t (MvPolynomial.map A.subtype b)).coeff n ∈ A := by
    intro b
    have he : line t₀ t (MvPolynomial.map A.subtype b) = Polynomial.map A.subtype
        (eval₂Hom Polynomial.C (fun i => Polynomial.C (⟨_,hk (t₀ i)⟩ : A) +
          Polynomial.X * Polynomial.C (⟨_,hk (t i - t₀ i)⟩ : A)) b) := by
      have hh : (line t₀ t).comp (MvPolynomial.map A.subtype) = (Polynomial.mapRingHom A.subtype).comp
        (eval₂Hom Polynomial.C (fun i => Polynomial.C (⟨_,hk (t₀ i)⟩ : A) +
          Polynomial.X * Polynomial.C (⟨_,hk (t i - t₀ i)⟩ : A))) := by
        apply ringHom_ext
        · intro c; simp [line]
        · intro i; simp [line]; ring
      exact RingHom.congr_fun hh b
    intro n
    rw [he,Polynomial.coeff_map]
    exact Subtype.property _
  have hr : a ∈ (MvPolynomial.map (σ := I) A.subtype).range := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_,ha m⟩,rfl⟩
  obtain ⟨b,rfl⟩ := hr
  exact h b n

/-- The Gauss lemma for a fraction N / P all of whose local representations factor through it. -/
theorem gauss_at (A : Subring F) (hA : ∀ x : F, IsIntegral A x → x ∈ A)
    (hk : ∀ c : K, algebraMap K F c ∈ A) (P N r : MvPolynomial I F) (t₀ : I → K)
    (hq : ∀ m, coeff m (P*r) ∈ A) (hn : ∀ m, coeff m (N*r) ∈ A)
    (h0 : at_ t₀ (P*r) ≠ 0) (hi : (at_ t₀ (P*r))⁻¹ ∈ A) (t : I → K) :
    at_ t P / at_ t₀ P ∈ A ∧ at_ t N / at_ t₀ P ∈ A := by
  constructor
  · have h := gauss_line A hA (line t₀ t P) (line t₀ t r)
      (by rw [← map_mul]; exact line_coeff A hk t₀ t _ hq)
      (by rw [← map_mul,line_zero]; exact h0) (by rw [← map_mul,line_zero]; exact hi)
    rwa [line_zero,line_one] at h
  · let g := line t₀ t P * (1-Polynomial.X) + line t₀ t N * Polynomial.X
    have hg : g * line t₀ t r = line t₀ t (P*r) * (1-Polynomial.X) + line t₀ t (N*r) * Polynomial.X := by
      rw [map_mul,map_mul]; ring
    have h0' : (g * line t₀ t r).eval 0 = at_ t₀ (P*r) := by
      rw [hg]; simp [line_zero]
    have h := gauss_line A hA g (line t₀ t r) (by
        intro n
        rw [hg,mul_sub,mul_one,Polynomial.coeff_add,Polynomial.coeff_sub]
        have hx (a : Polynomial F) (ha : ∀ n, a.coeff n ∈ A) : (a*Polynomial.X).coeff n ∈ A := by
          cases n with
          | zero => rw [Polynomial.mul_coeff_zero,Polynomial.coeff_X_zero,mul_zero]; exact A.zero_mem
          | succ n => rw [Polynomial.coeff_mul_X]; exact ha n
        exact A.add_mem (A.sub_mem (line_coeff A hk t₀ t _ hq n) (hx _ (line_coeff A hk t₀ t _ hq)))
          (hx _ (line_coeff A hk t₀ t _ hn)))
      (by rw [h0']; exact h0) (by rw [h0']; exact hi)
    have h1 : g.eval 1 = at_ t N := by simp [g,line_one]
    have h2 : g.eval 0 = at_ t₀ P := by simp [g,line_zero]
    rwa [h1,h2] at h

theorem denominator {R Z : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Fintype Z]
    (q : R) (hq : q ≠ 0) (M : Z → R) :
    ∃ P : R, P ≠ 0 ∧ ∃ N : Z → R, (∀ z, P * M z = q * N z) ∧
      ∀ e, (∀ z, q ∣ e * M z) → P ∣ e := by
  classical
  let := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid R))
  have hex (z : Z) : ∃ p, ∀ e, q ∣ e * M z ↔ p ∣ e := by
    obtain ⟨p,hp⟩ := gcd_dvd_left q (M z)
    have hg : gcd q (M z) ≠ 0 := fun h => hq (by rw [hp,h,zero_mul])
    refine ⟨p,fun e => ?_⟩
    rw [← dvd_mul_gcd_iff_dvd_mul]
    generalize gcd q (M z) = g at hp hg
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c,mul_left_cancel₀ hg (by linear_combination hc + c*hp)⟩
    · rintro ⟨c,rfl⟩
      exact ⟨c,by linear_combination -c*hp⟩
  choose p hp using hex
  have hall : ∃ P, ∀ e, P ∣ e ↔ ∀ z, p z ∣ e :=
    ⟨Finset.univ.lcm p,fun e => by simp [Finset.lcm_dvd_iff]⟩
  obtain ⟨P,hP⟩ := hall
  have h1 : P ∣ q := (hP q).mpr fun z => (hp z q).mp (dvd_mul_right _ _)
  refine ⟨P,fun h => hq (by rw [h] at h1; exact zero_dvd_iff.mp h1),?_⟩
  choose N hN using fun z => (hp z P).mpr ((hP P).mp dvd_rfl z)
  exact ⟨N,hN,fun e he => (hP e).mpr fun z => (hp z e).mp (he z)⟩

end
end MO364658.Trans

namespace MO364658.Trans
open MvPolynomial
noncomputable section
variable {K S R L I J : Type} [Field K] [CommRing S] [Algebra K S]
    [CommRing R] [Algebra K R] [CommRing L] [Algebra K L]

def valAt (R : Type) [CommRing R] [Algebra K R] (s : S) (y : S →ₐ[K] K) := algebraMap K R (y s)

def families (K S R : Type) [Field K] [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] :=
  Submodule.span R (Set.range (valAt (K := K) (S := S) R))

theorem val_mem (s : S) : valAt (K := K) R s ∈ families K S R :=
  Submodule.subset_span (Set.mem_range_self _)

theorem family_apply {g : (S →ₐ[K] K) → R} (h : g ∈ families K S R)
    (l : R →ₗ[K] K) : ∃ s : S, ∀ y, l (g y) = y s := by
  induction h using Submodule.span_induction generalizing l with
  | mem x hx =>
    obtain ⟨s,rfl⟩ := hx
    refine ⟨l 1 • s,fun y => ?_⟩
    change l (algebraMap K R (y s)) = _
    rw [Algebra.algebraMap_eq_smul_one,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  | zero => exact ⟨0,fun _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx l
    obtain ⟨b,hb⟩ := hy l
    exact ⟨a+b,fun z => by simp only [Pi.add_apply,map_add,ha,hb]⟩
  | smul c x _ hx => exact hx (l.comp (LinearMap.mul K R c))

theorem family_map {g : (S →ₐ[K] K) → R} (h : g ∈ families K S R) (u : R →ₐ[K] L) :
    (fun y => u (g y)) ∈ families K S L := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,rfl⟩ := hx
    simp only [valAt,u.commutes]; exact val_mem s
  | zero => simp only [Pi.zero_apply,map_zero]; exact (families K S L).zero_mem
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,map_add]
    exact (families K S L).add_mem hx hy
  | smul c x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact (families K S L).smul_mem (u c) hx

theorem family_avoid {g : (S →ₐ[K] K) → R} (h : g ∈ families K S R)
    {y : S →ₐ[K] K} (hy : g y ≠ 0) :
    ∃ s : S, s ≠ 0 ∧ ∀ z, z s ≠ 0 → g z ≠ 0 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K hy
  obtain ⟨s,hs⟩ := family_apply h l
  refine ⟨s,fun he => hl (by rw [hs,he,map_zero]),fun z hz h0 => hz ?_⟩
  rw [← hs,h0,map_zero]

def substAt (R : Type) [CommRing R] [Algebra K R] (t : I → S) (y : S →ₐ[K] K) :
    MvPolynomial I R →+* R :=
  eval (fun i => algebraMap K R (y (t i)))

theorem subst_C (t : I → S) (y : S →ₐ[K] K) (r : R) :
    substAt R t y (C r) = r := eval_C _

theorem subst_X (t : I → S) (y : S →ₐ[K] K) (i : I) :
    substAt R t y (X i) = algebraMap K R (y (t i)) := eval_X _

theorem subst_map (t : I → S) (y : S →ₐ[K] K) (u : R →ₐ[K] L) (a : MvPolynomial I R) :
    substAt L t y (MvPolynomial.map u.toRingHom a) = u (substAt R t y a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp only [map_C,subst_C]; rfl
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X a i h => rw [map_mul,map_mul,h,map_X,subst_X,map_mul,subst_X,map_mul,u.commutes]

theorem subst_self (t : I → S) (y : S →ₐ[K] K) (a : MvPolynomial I K) :
    substAt K t y a = y (aeval t a) := by
  rw [comp_aeval_apply,aeval_eq_eval]
  rfl

theorem subst_base (t : I → S) (y : S →ₐ[K] K) (a : MvPolynomial I K) :
    substAt R t y (MvPolynomial.map (algebraMap K R) a) = algebraMap K R (y (aeval t a)) := by
  rw [← subst_self]
  exact subst_map t y (Algebra.ofId K R) a

theorem subst_linear (t : I → S) (a : MvPolynomial I R) (l : R →ₗ[K] K) :
    ∃ q : MvPolynomial I K, (∀ y : S →ₐ[K] K, l (substAt R t y a) = y (aeval t q)) ∧
      ∀ m, coeff m q = l (coeff m a) := by
  classical
  let q := ∑ m ∈ a.support, monomial m (l (coeff m a))
  refine ⟨q,fun y => ?_,fun m => ?_⟩
  · conv => lhs; rw [a.as_sum]
    rw [← subst_self]
    simp only [q,map_sum,monomial_eq,Finsupp.prod,map_mul,map_prod,map_pow,subst_C,subst_X,
      Algebra.algebraMap_self_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [← map_pow, ← map_prod]
    rw [mul_comm (coeff i a),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  · by_cases h : coeff m a = 0
    · simp [q,coeff_sum,MvPolynomial.coeff_monomial,h]
    simp [q,coeff_sum,MvPolynomial.coeff_monomial,mem_support_iff.mpr h]

end
end MO364658.Trans

namespace MO364658.Trans
open MvPolynomial
noncomputable section

variable {K S R I J : Type} [Field K] [CommRing S] [Algebra K S]

theorem clear_span {P : Type} [CommRing P] [IsDomain P] [Algebra P S] [Module.Finite P S]
    (V : Submodule P S) (h : ∀ x : S, ∃ a : P, a ≠ 0 ∧ a • x ∈ V) :
    ∃ d : P, d ≠ 0 ∧ ∀ x : S, d • x ∈ V := by
  classical
  obtain ⟨s,hs⟩ := (inferInstance : Module.Finite P S).fg_top
  choose a ha hv using h
  let d := ∏ x ∈ s, a x
  refine ⟨d,Finset.prod_ne_zero_iff.mpr (fun i _ => ha i),fun x => ?_⟩
  have hx : x ∈ Submodule.span P (s : Set S) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c,hc⟩ : a y ∣ d := Finset.dvd_prod_of_mem a hy
    rw [hc,mul_comm,mul_smul]; exact V.smul_mem _ (hv y)
  | zero => rw [smul_zero]; exact V.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact V.add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact V.smul_mem _ hx

structure Coords (K S I J : Type) [Field K] [CommRing S] [Algebra K S] [Fintype J] where
  dense : ∀ x : S, x ≠ 0 → ∃ y : S →ₐ[K] K, y x ≠ 0
  t : I → S
  inj : Function.Injective (aeval (R := K) t)
  b : J → S
  j : J
  bn : b j ≠ 0
  indep : ∀ a : J → MvPolynomial I K, ∑ j, aeval t (a j) * b j = 0 → ∀ j, a j = 0
  d : MvPolynomial I K
  dn : d ≠ 0
  expand : ∀ x : S, ∃ a : J → MvPolynomial I K, aeval t d * x = ∑ j, aeval t (a j) * b j

theorem noether [IsDomain S] [Algebra.FiniteType K S]
    (hd : ∀ x : S, x ≠ 0 → ∃ y : S →ₐ[K] K, y x ≠ 0) :
    ∃ (I J : Type) (_ : Fintype J), Nonempty (Coords K S I J) := by
  classical
  obtain ⟨n,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg K S
  let P := MvPolynomial (Fin n) K
  let : Algebra P S := g.toRingHom.toAlgebra
  have : Module.Finite P S := hf
  obtain ⟨s,hs,h⟩ := exists_maximal_linearIndepOn P (id : S → S)
  let b : s → S := Subtype.val
  have hl : LinearIndependent P b := hs
  have := hl.finite_of_isNoetherian
  let := Fintype.ofFinite s
  have h' (x : S) : ∃ a : P, a ≠ 0 ∧ a • x ∈ Submodule.span P (Set.range b) := by
    by_cases hx : x ∈ s
    · exact ⟨1,one_ne_zero,by rw [one_smul]; exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩⟩
    obtain ⟨a,ha,hv⟩ := h x hx
    refine ⟨a,ha,?_⟩
    rw [show Set.range b = id '' s by ext z; simp [b]]
    exact hv
  obtain ⟨d,hd',he⟩ := clear_span _ h'
  have he' (x : S) : ∃ a : s → P, g d * x = ∑ i, g (a i) * b i := by
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun P).mp (he x)
    refine ⟨a,?_⟩
    simp only [Algebra.smul_def] at ha
    exact ha.symm
  have hn : Nonempty s := by
    by_contra! hn
    obtain ⟨a,ha⟩ := he' 1
    rw [mul_one,Fintype.sum_empty] at ha
    exact hd' ((map_eq_zero_iff g hg).mp ha)
  let j := hn.some
  let t := g ∘ X
  have ht : aeval (R := K) t = g := (aeval_unique g).symm
  refine ⟨Fin n,s,inferInstance,⟨hd,t,ht.symm ▸ hg,b,j,hl.ne_zero j,?_,d,hd',?_⟩⟩
  · intro a h
    rw [ht] at h
    apply Fintype.linearIndependent_iff.mp hl
    simp only [Algebra.smul_def]
    exact h
  · rw [ht]; exact he'

end
end MO364658.Trans

namespace MO364658.Trans.Coords
open MvPolynomial
noncomputable section
variable {K S R L I J : Type} [Field K] [CommRing S] [Algebra K S] [Fintype J]
    [CommRing R] [Algebra K R] [CommRing L] [Algebra K L] (D : Coords K S I J)

def expr (a : J → MvPolynomial I R) (y : S →ₐ[K] K) :=
  ∑ j, algebraMap K R (y (D.b j)) * substAt R D.t y (a j)

theorem expr_mul (a : J → MvPolynomial I R) (y : S →ₐ[K] K) (c : MvPolynomial I R) :
    D.expr (fun j => c * a j) y = substAt R D.t y c * D.expr a y := by
  unfold expr
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul,mul_left_comm]

theorem expr_map (a : J → MvPolynomial I R) (y : S →ₐ[K] K) (u : R →ₐ[K] L) :
    D.expr (fun j => MvPolynomial.map u.toRingHom (a j)) y = u (D.expr a y) := by
  simp only [expr,subst_map,map_sum,map_mul,u.commutes]

variable [IsDomain S]

include D in
theorem detect {s x : S} (hs : s ≠ 0) (h : ∀ y : S →ₐ[K] K, y s ≠ 0 → y x = 0) :
    x = 0 := by
  by_contra hx
  obtain ⟨y,hy⟩ := D.dense _ (mul_ne_zero hs hx)
  rw [map_mul] at hy
  exact (right_ne_zero_of_mul hy) (h _ (left_ne_zero_of_mul hy))

theorem independent (a : J → MvPolynomial I R) {s : S} (hs : s ≠ 0)
    (ha : ∀ y : S →ₐ[K] K, y s ≠ 0 → D.expr a y = 0) :
    ∀ j, a j = 0 := by
  intro j
  ext m
  rw [coeff_zero]
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K hn
  choose q hq hc using fun i => subst_linear D.t (a i) l
  have h : ∑ i, aeval D.t (q i) * D.b i = 0 := by
    apply D.detect hs
    intro y hy
    have hh := congrArg l (ha y hy)
    simp only [expr,map_sum,← Algebra.smul_def,map_smul,hq,smul_eq_mul,map_zero] at hh
    simpa only [map_sum,map_mul,mul_comm] using hh
  exact hl (by rw [← hc,D.indep q h j,coeff_zero])

theorem avoid (a : MvPolynomial I R) (ha : a ≠ 0) :
    ∃ s : S, s ≠ 0 ∧ ∀ y : S →ₐ[K] K, y s ≠ 0 → substAt R D.t y a ≠ 0 := by
  have hm : ∃ m, coeff m a ≠ 0 := by
    by_contra! h
    exact ha (by ext m; rw [h m,coeff_zero])
  obtain ⟨m,hm⟩ := hm
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K hm
  obtain ⟨q,hq,hc⟩ := subst_linear D.t a l
  have hn : q ≠ 0 := fun h => hl (by rw [← hc,h,coeff_zero])
  exact ⟨aeval D.t q,(map_ne_zero_iff _ D.inj).mpr hn,
    fun y hy he => hy (by rw [← hq,he,map_zero])⟩

theorem compare (a c : J → MvPolynomial I R) (d e : MvPolynomial I R)
    (h : ∀ y : S →ₐ[K] K, substAt R D.t y d * D.expr a y =
      substAt R D.t y e * D.expr c y) : ∀ j, d * a j = e * c j := by
  have he (y : S →ₐ[K] K) (_ : y 1 ≠ 0) :
      D.expr (fun j => d*a j - e*c j) y = 0 := by
    specialize h y
    rw [← sub_eq_zero,← D.expr_mul,← D.expr_mul] at h
    simp only [expr,map_sub,mul_sub,Finset.sum_sub_distrib]
    exact h
  exact fun j => sub_eq_zero.mp (D.independent _ one_ne_zero he j)

end
end MO364658.Trans.Coords

namespace MO364658.Trans
open MvPolynomial
theorem family_mul {K S R : Type} [Field K] [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]
    {g : (S →ₐ[K] K) → R} (h : g ∈ families K S R) (s : S) :
    (fun y => g y * algebraMap K R (y s)) ∈ families K S R := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    have h := val_mem (K := K) (R := R) (a*s)
    have he : (fun y : S →ₐ[K] K => valAt (K := K) R a y * algebraMap K R (y s)) = valAt R (a*s) := by
      funext y; simp only [valAt,map_mul]
    rwa [he]
  | zero =>
    have he : (fun y : S →ₐ[K] K => (0 : (S →ₐ[K] K) → R) y * algebraMap K R (y s)) = 0 := by
      funext y; simp
    rw [he]; exact (families K S R).zero_mem
  | add x y _ _ hx hy =>
    have h := (families K S R).add_mem hx hy
    have he : (fun z : S →ₐ[K] K => (x+y) z * algebraMap K R (z s)) =
      (fun z => x z * algebraMap K R (z s)) + (fun z => y z * algebraMap K R (z s)) := by
      funext z; simp only [Pi.add_apply,add_mul]
    rw [he]; exact h
  | smul c x _ hx =>
    have h := (families K S R).smul_mem c hx
    have he : (fun z : S →ₐ[K] K => (c • x) z * algebraMap K R (z s)) =
      c • (fun z => x z * algebraMap K R (z s)) := by
      funext z; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [he]; exact h
end MO364658.Trans

namespace MO364658.Trans.Coords
open MvPolynomial
noncomputable section
variable {K S R L I J : Type} [Field K] [CommRing S] [Algebra K S] [Fintype J]
    [CommRing R] [Algebra K R] [Field L] [Algebra K L] (D : Coords K S I J)

theorem express {g : (S →ₐ[K] K) → R} (h : g ∈ families K S R) :
    ∃ a : J → MvPolynomial I R, ∀ y, algebraMap K R (y (aeval D.t D.d)) * g y = D.expr a y := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨a,ha⟩ := D.expand s
    refine ⟨fun j => MvPolynomial.map (algebraMap K R) (a j),fun y => ?_⟩
    simp only [valAt,expr,subst_base,← map_mul,ha,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  | zero => exact ⟨0,fun y => by simp [expr]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,fun z => ?_⟩
    rw [Pi.add_apply,mul_add,ha,hb]
    simp only [expr,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    refine ⟨fun j => C c * a j,fun z => ?_⟩
    rw [expr_mul,subst_C,← ha,Pi.smul_apply,smul_eq_mul]
    ring

variable [IsDomain S]

theorem cramer {Z : Type} {G : (S →ₐ[K] K) → R} (hG : G ∈ families K S R)
    {H : Z → (S →ₐ[K] K) → R} (hH : ∀ z, H z ∈ families K S R) :
    ∃ (q : MvPolynomial I R) (M : Z → J → MvPolynomial I R),
      (∀ z y, substAt R D.t y q * algebraMap K R (y (D.b D.j)) * H z y = G y * D.expr (M z) y) ∧
      ∀ (L : Type) [Field L] [Algebra K L] (ψ : R →ₐ[K] L), (∃ y, ψ (G y) ≠ 0) →
        MvPolynomial.map ψ.toRingHom q ≠ 0 := by
  classical
  choose A hA using fun i => D.express (family_mul hG (D.b i))
  choose E hE using fun z i => D.express (family_mul (hH z) (D.b i))
  let M₀ : Matrix J J (MvPolynomial I R) := Matrix.of A
  let e := algebraMap K R
  refine ⟨M₀.det,fun z j => ∑ i, M₀.adjugate D.j i * E z i j,?_,?_⟩
  · intro z y
    let w := substAt R D.t y
    have h1 : w M₀.det * e (y (D.b D.j)) =
        ∑ i, w (M₀.adjugate D.j i) * (e (y (aeval D.t D.d)) * (G y * e (y (D.b i)))) := by
      have hh (j : J) : ∑ i, w (M₀.adjugate D.j i) * w (M₀ i j) = if D.j = j then w M₀.det else 0 := by
        have := congrFun (congrFun M₀.adjugate_mul D.j) j
        rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at this
        have := congrArg w this
        rw [map_sum] at this
        simp only [map_mul] at this
        rw [this]
        split_ifs <;> simp
      calc w M₀.det * e (y (D.b D.j)) = ∑ j, e (y (D.b j)) * ∑ i, w (M₀.adjugate D.j i) * w (M₀ i j) := by
            simp only [hh,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
            rw [mul_comm]
        _ = ∑ i, w (M₀.adjugate D.j i) * ∑ j, e (y (D.b j)) * w (M₀ i j) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := Finset.sum_congr rfl fun i _ => by rw [hA]; rfl
    change w M₀.det * e (y (D.b D.j)) * H z y = _
    rw [h1,Finset.sum_mul]
    have h2 : D.expr (fun j => ∑ i, M₀.adjugate D.j i * E z i j) y =
        ∑ i, w (M₀.adjugate D.j i) * D.expr (E z i) y := by
      simp only [expr,map_sum,map_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        change _ = w _ * _; ring
    rw [h2,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hE]
    change _ = G y * (_ * (e _ * (_ * e _)))
    ring
  · intro L _ _ ψ hy h0
    obtain ⟨y₀,hy₀⟩ := hy
    have hd : (M₀.map (MvPolynomial.map ψ.toRingHom)).det = 0 := by
      have := (MvPolynomial.map (σ := I) ψ.toRingHom).map_det M₀
      rw [h0] at this
      exact this.symm
    obtain ⟨c,hc,hc'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
    obtain ⟨s,hs,hs'⟩ := family_avoid (family_map hG ψ) hy₀
    have hdn : aeval D.t D.d ≠ 0 := (map_ne_zero_iff _ D.inj).mpr D.dn
    apply hc
    funext j
    refine D.independent c (mul_ne_zero hs hdn) ?_ j
    intro y hy
    rw [map_mul] at hy
    have hG' := hs' y (left_ne_zero_of_mul hy)
    have hdy := (map_ne_zero (algebraMap K L)).mpr (right_ne_zero_of_mul hy)
    have hAy (i : J) : algebraMap K L (y (aeval D.t D.d)) * (ψ (G y) * algebraMap K L (y (D.b i))) =
        D.expr (fun j => MvPolynomial.map ψ.toRingHom (M₀ i j)) y := by
      have := congrArg ψ (hA i y)
      rw [map_mul,map_mul,ψ.commutes,ψ.commutes] at this
      rw [this]
      exact (D.expr_map (A i) y ψ).symm
    have hz : ∑ i, substAt L D.t y (c i) * D.expr (fun j => MvPolynomial.map ψ.toRingHom (M₀ i j)) y = 0 := by
      have h1 (j : J) : ∑ i, substAt L D.t y (c i) * substAt L D.t y (MvPolynomial.map ψ.toRingHom (M₀ i j)) = 0 := by
        have := congrArg (substAt L D.t y) (congrFun hc' j)
        rw [Matrix.vecMul,dotProduct,map_sum] at this
        simpa only [map_mul,Matrix.map_apply,Pi.zero_apply,map_zero] using this
      simp only [expr,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← mul_zero (algebraMap K L (y (D.b j))),← h1 j,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have he : algebraMap K L (y (aeval D.t D.d)) * ψ (G y) * D.expr c y = 0 := by
      rw [← hz,expr,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hAy]; ring
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hdy hG')

end
end MO364658.Trans.Coords

namespace MO364658.Trans.Coords
open MvPolynomial
noncomputable section
variable {K S I J : Type} [Field K] [CommRing S] [Algebra K S] [Fintype J] [IsDomain S]
    {F X Z : Type} [Field F] [Algebra K F] [TopologicalSpace X]

/-- A local presentation of the translated functions near x. -/
def Local (A : X → Subring F) (φ : Z → (S →ₐ[K] K) → F) (x : X) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (ι : R →ₐ[K] F) (k : Type) (_ : Field k)
    (_ : Algebra K k) (ψ : R →ₐ[K] k) (G : (S →ₐ[K] K) → R) (H : Z → (S →ₐ[K] K) → R),
    G ∈ families K S R ∧ (∀ z, H z ∈ families K S R) ∧ (∃ y, ψ (G y) ≠ 0) ∧
    (∀ z y, ι (G y) ≠ 0 → φ z y * ι (G y) = ι (H z y)) ∧
    ∀ r, ψ r ≠ 0 → ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ v ∈ N,
      (∀ r', ι r' ∈ A v) ∧ ι r ≠ 0 ∧ (ι r)⁻¹ ∈ A v

variable (D : Coords K S I J)

theorem local_poly {A : X → Subring F} {φ : Z → (S →ₐ[K] K) → F} {x : X}
    (h : Local A φ x) :
    ∃ (q : MvPolynomial I F) (M : Z → J → MvPolynomial I F), q ≠ 0 ∧
      (∃ s : S, s ≠ 0 ∧ ∀ y : S →ₐ[K] K, y s ≠ 0 → ∀ z,
        substAt F D.t y q * (algebraMap K F (y (D.b D.j)) * φ z y) = D.expr (M z) y) ∧
      ∀ s : S, s ≠ 0 → ∃ y : S →ₐ[K] K, y s ≠ 0 ∧ ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ v ∈ N,
        (∀ m, coeff m q ∈ A v) ∧ (∀ z j m, coeff m (M z j) ∈ A v) ∧
        substAt F D.t y q ≠ 0 ∧ (substAt F D.t y q)⁻¹ ∈ A v := by
  obtain ⟨R,_,_,ι,k,_,_,ψ,G,H,hG,hH,⟨y₀,hy₀⟩,hφ,hN⟩ := h
  obtain ⟨q,M,hM,hq⟩ := D.cramer hG hH
  have hι : ι (G y₀) ≠ 0 := by
    obtain ⟨N,_,hx,h⟩ := hN _ hy₀
    exact (h x hx).2.1
  refine ⟨MvPolynomial.map ι.toRingHom q,fun z j => MvPolynomial.map ι.toRingHom (M z j),
    hq F ι ⟨y₀,hι⟩,?_,?_⟩
  · obtain ⟨s,hs,hs'⟩ := family_avoid (family_map hG ι) hι
    refine ⟨s,hs,fun y hy z => ?_⟩
    have hg := hs' y hy
    have h := congrArg ι (hM z y)
    rw [map_mul,map_mul,map_mul,ι.commutes,← hφ z y hg] at h
    rw [subst_map,expr_map]
    apply mul_right_cancel₀ hg
    linear_combination h
  · intro s hs
    obtain ⟨s',hs',h'⟩ := D.avoid _ (hq k ψ ⟨y₀,hy₀⟩)
    obtain ⟨y,hy⟩ := D.dense _ (mul_ne_zero hs hs')
    rw [map_mul] at hy
    have hh := h' y (right_ne_zero_of_mul hy)
    rw [subst_map] at hh
    obtain ⟨N,hNo,hx,h⟩ := hN _ hh
    refine ⟨y,left_ne_zero_of_mul hy,N,hNo,hx,fun v hv => ?_⟩
    obtain ⟨h1,h2,h3⟩ := h v hv
    rw [subst_map]
    refine ⟨fun m => ?_,fun z j m => ?_,h2,h3⟩
    · rw [coeff_map]; exact h1 _
    · rw [coeff_map]; exact h1 _

include D in
theorem ratio [Nonempty X] [Fintype Z] (A : X → Subring F) (hA : ∀ v (x : F), IsIntegral (A v) x → x ∈ A v)
    (hK : ∀ v (c : K), algebraMap K F c ∈ A v) (φ : Z → (S →ₐ[K] K) → F)
    (hφ : ∀ x, Local A φ x) :
    ∃ (s : S) (g : (S →ₐ[K] K) → F), s ≠ 0 ∧ (∀ y, y s ≠ 0 → g y ≠ 0) ∧
      (∀ x, ∃ y₀ : S →ₐ[K] K, y₀ s ≠ 0 ∧ ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ v ∈ N, ∀ y, g y / g y₀ ∈ A v) ∧
      ∀ y, y s ≠ 0 → ∀ v, (∀ y', y' s ≠ 0 → g y' / g y ∈ A v) → ∀ z, φ z y ∈ A v := by
  obtain ⟨Q₀,M₀,hQ₀,⟨s₀,hs₀,h₀⟩,_⟩ := D.local_poly (hφ (Classical.arbitrary X))
  obtain ⟨P,hP,N,hN,hmin⟩ := denominator Q₀ hQ₀ (fun z : Z × J => M₀ z.1 z.2)
  obtain ⟨s₁,hs₁,h₁⟩ := D.avoid _ hP
  obtain ⟨s₂,hs₂,h₂⟩ := D.avoid _ hQ₀
  let u := D.b D.j
  let s := s₀*s₁*s₂*u
  have hs : s ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hs₁) hs₂) D.bn
  have hsy (y : S →ₐ[K] K) (hy : y s ≠ 0) : y s₀ ≠ 0 ∧ y s₁ ≠ 0 ∧ y s₂ ≠ 0 ∧ y u ≠ 0 := by
    simp only [s,map_mul] at hy
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hy),right_ne_zero_of_mul hy⟩
  have key (x : X) : ∃ y₀ : S →ₐ[K] K, y₀ s ≠ 0 ∧ ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ v ∈ W, ∀ y : S →ₐ[K] K,
      substAt F D.t y P / substAt F D.t y₀ P ∈ A v ∧
      ∀ z j, substAt F D.t y (N (z,j)) / substAt F D.t y₀ P ∈ A v := by
    obtain ⟨Q,M,hQ,⟨s',hs',h'⟩,hx⟩ := D.local_poly (hφ x)
    have hc (z : Z) (j : J) : Q * M₀ z j = Q₀ * M z j := by
      have hh := D.independent (fun j => Q * M₀ z j - Q₀ * M z j) (mul_ne_zero hs₀ hs') (by
        intro y hy
        rw [map_mul] at hy
        have h1 := h₀ y (left_ne_zero_of_mul hy) z
        have h2 := h' y (right_ne_zero_of_mul hy) z
        have he : D.expr (fun j => Q * M₀ z j - Q₀ * M z j) y =
            D.expr (fun j => Q * M₀ z j) y - D.expr (fun j => Q₀ * M z j) y := by
          simp only [expr,map_sub,mul_sub,Finset.sum_sub_distrib]
        rw [he,expr_mul,expr_mul]
        rw [← h1,← h2]
        ring) j
      exact sub_eq_zero.mp hh
    obtain ⟨r,hr⟩ := hmin Q (fun z => ⟨_,hc z.1 z.2⟩)
    have hM (z : Z) (j : J) : M z j = N (z,j) * r := by
      apply mul_left_cancel₀ hQ₀
      rw [← hc,hr]
      linear_combination r * hN (z,j)
    obtain ⟨y₀,hy₀,W,hW,hxW,hv⟩ := hx s hs
    refine ⟨y₀,hy₀,W,hW,hxW,fun v hvW y => ?_⟩
    obtain ⟨v1,v2,v3,v4⟩ := hv v hvW
    rw [hr] at v1 v3 v4
    refine ⟨?_,fun z j => ?_⟩
    · exact (gauss_at (A v) (hA v) (hK v) P 0 r (fun i => y₀ (D.t i)) v1
        (fun m => by rw [zero_mul,coeff_zero]; exact (A v).zero_mem) v3 v4 (fun i => y (D.t i))).1
    · exact (gauss_at (A v) (hA v) (hK v) P (N (z,j)) r (fun i => y₀ (D.t i)) v1
        (fun m => by rw [← hM]; exact v2 z j m) v3 v4 (fun i => y (D.t i))).2
  refine ⟨s,fun y => substAt F D.t y P,hs,fun y hy => h₁ y (hsy y hy).2.1,fun x => ?_,?_⟩
  · obtain ⟨y₀,hy₀,W,hW,hx,h⟩ := key x
    exact ⟨y₀,hy₀,W,hW,hx,fun v hv y => (h v hv y).1⟩
  · intro y hy v hv z
    obtain ⟨y₀,hy₀,W,hW,hx,h⟩ := key v
    obtain ⟨g0,g1,g2,g3⟩ := hsy y hy
    have hPy := h₁ y g1
    have hPy₀ := h₁ y₀ (hsy y₀ hy₀).2.1
    have hQy := h₂ y g2
    have hu : algebraMap K F (y u) ≠ 0 := (map_ne_zero _).mpr g3
    have hN' (j : J) : substAt F D.t y (N (z,j)) / substAt F D.t y P ∈ A v := by
      have := (A v).mul_mem ((h v hx y).2 z j) (hv y₀ hy₀)
      rwa [div_mul_div_cancel₀ hPy₀] at this
    have he : φ z y = algebraMap K F (y u)⁻¹ * ∑ j, algebraMap K F (y (D.b j)) *
        (substAt F D.t y (N (z,j)) / substAt F D.t y P) := by
      have h1 := h₀ y g0 z
      have h2 : substAt F D.t y P * D.expr (M₀ z) y = substAt F D.t y Q₀ * D.expr (fun j => N (z,j)) y := by
        rw [← expr_mul,← expr_mul]
        exact congrArg (fun a => D.expr a y) (funext fun j => hN (z,j))
      rw [← h1] at h2
      have h3 : substAt F D.t y P * (algebraMap K F (y u) * φ z y) = D.expr (fun j => N (z,j)) y :=
        mul_left_cancel₀ hQy (by rw [← h2]; ring)
      have h4 : ∑ j, algebraMap K F (y (D.b j)) * (substAt F D.t y (N (z,j)) / substAt F D.t y P) =
          D.expr (fun j => N (z,j)) y / substAt F D.t y P := by
        rw [expr,Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
      rw [h4,← h3,map_inv₀,mul_div_cancel_left₀ _ hPy,inv_mul_cancel_left₀ hu]
    rw [he]
    exact (A v).mul_mem (hK v _) ((A v).sum_mem fun j _ => (A v).mul_mem (hK v _) (hN' j))

end
end MO364658.Trans.Coords

namespace MO364658.Geo
open TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] (f : X ⟶ Spec (.of K))

include f in
theorem affine_in [UniversallyClosed f] (U W : X.Opens) [Nonempty U] (hW : IsAffineOpen W) (hi : U ≤ W)
    (h : ∀ x : X, ∃ b ∈ reg U, b ≠ 0 ∧ b⁻¹ ∈ loc x ∧ (b ∈ loc x → x ∈ U)) : IsAffineOpen U := by
  have : Nonempty W := ⟨⟨genericPoint X,hi (gen_mem U)⟩⟩
  let j := homOfLE hi
  refine isAffineOpen_of_isAffineOpen_basicOpen U
    {c | ∃ r : Γ(X,W), X.basicOpen r ≤ U ∧ c = X.presheaf.map j.op r} ?_ ?_
  · let I := Ideal.span {c : Γ(X,U) | ∃ r : Γ(X,W), X.basicOpen r ≤ U ∧ c = X.presheaf.map j.op r}
    let e := ringEquiv U
    by_contra hh
    have hI : I.map e.toRingHom ≠ ⊤ := by
      intro he
      have hc := congrArg (Ideal.comap e.toRingHom) he
      rw [Ideal.comap_map_of_bijective _ (show Function.Bijective e.toRingHom from e.bijective),Ideal.comap_top] at hc
      exact hh hc
    obtain ⟨V,hV,hv⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    obtain ⟨x,hx,hx'⟩ := centre_exists f V (fun a => hV (base_reg f U a))
    obtain ⟨b,hb,hb0,hb1,hb2⟩ := h x
    have hxU : x ∈ U := hb2 (hx' b hb0 hb1 (hV hb))
    obtain ⟨r,hr,hxr⟩ := hW.exists_basicOpen_le ⟨x,hxU⟩ (hi hxU)
    have hr' := (basic_iff r (hi hxU)).mp hxr
    have hn : X.germToFunctionField W r ∈ V.nonunits := by
      refine hv ⟨e (X.presheaf.map j.op r),Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨r,hr,rfl⟩),?_⟩
      exact germ_map j r
    exact ((V.mem_nonunits_iff_or.mp hn).resolve_left hr'.1) (hx hr'.2)
  · rintro _ ⟨r,hr,rfl⟩
    have he := X.basicOpen_res r j.op
    have hh : X.basicOpen (X.presheaf.map j.op r) = X.basicOpen r := by
      refine he.trans ?_
      exact inf_eq_right.mpr hr
    rw [hh]
    exact hW.basicOpen r

theorem ample_of_family [UniversallyClosed f] {Y : Type} (g : Y → X.functionField) (hg : ∀ y, g y ≠ 0)
    (h1 : ∀ x : X, ∃ y₀ : Y, ∃ N : X.Opens, x ∈ N ∧ ∀ v ∈ N, ∀ y, g y / g y₀ ∈ loc v)
    (h2 : ∀ y, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ v, (∀ y', g y' / g y ∈ loc v) → v ∈ U) :
    Nonempty (Ample X) := by
  choose q N hN hq using h1
  let V (x : X) : X.Opens :=
    { carrier := {v | ∀ y, g y / g (q x) ∈ loc v}
      is_open' := by
        apply isOpen_iff_forall_mem_open.mpr
        intro v hv
        exact ⟨N v ∩ {u | g (q v) / g (q x) ∈ loc u},
          fun u hu y => mul_ratio (hg _) (hq v u hu.1 y) hu.2,
          (N v).isOpen.inter (isOpen_loc _),hN v,hv _⟩ }
  have hV (x v : X) : v ∈ V x ↔ g (q v) / g (q x) ∈ loc v :=
    ⟨fun h => h _,fun h y => mul_ratio (hg _) (hq v v (hN v) y) h⟩
  have hne (x : X) : Nonempty (V x) := ⟨⟨x,fun y => hq x x (hN x) y⟩⟩
  refine ⟨⟨fun x => g (q x),fun x => hg _,fun x v => hq v v (hN v) _,V,hV,fun x => ?_⟩⟩
  obtain ⟨W,hW,hw⟩ := h2 (q x)
  have := hne x
  apply affine_in f (V x) W hW (fun v hv => hw v hv)
  intro w
  refine ⟨g (q w) / g (q x),mem_reg.mpr fun v hv => hv _,div_ne_zero (hg _) (hg _),?_,(hV x w).mpr⟩
  rw [inv_div]
  exact hq w w (hN w) _

end
end MO364658.Geo

namespace MO364658.Trans
open TensorProduct

theorem present {S T Z : Type} [CommRing S] [CommRing T] [Finite Z] {X : Scheme.{0}}
    (i : Spec (.of S) ⟶ X) [IsOpenImmersion i] (j : Spec (.of T) ⟶ X) (t : Spec (.of T))
    (ht : j t ∈ Set.range i) (z : Z → S) :
    ∃ (G : T) (H : Z → T), G ∉ t.asIdeal ∧ ∀ (E : Type) [CommRing E] (e : T →+* E), IsUnit (e G) →
      ∃ θ : S →+* E, Spec.map (CommRingCat.ofHom θ) ≫ i = Spec.map (CommRingCat.ofHom e) ≫ j ∧
        ∀ k, θ (z k) * e G = e (H k) := by
  obtain ⟨_,⟨G,rfl⟩,htG,hG⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show t ∈ (j ⁻¹ᵁ i.opensRange : Set _) from ht) (j ⁻¹ᵁ i.opensRange).isOpen
  let L := Localization.Away G
  let l : Spec (.of L) ⟶ Spec (.of T) := Spec.map (CommRingCat.ofHom (algebraMap T L))
  have hl : Set.range (l ≫ j) ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    apply hG
    exact (PrimeSpectrum.localization_away_comap_range L G).le ⟨x,rfl⟩
  let w := IsOpenImmersion.lift i (l ≫ j) hl
  have hw : w ≫ i = l ≫ j := IsOpenImmersion.lift_fac _ _ _
  let ρ : S →+* L := (Spec.preimage w).hom
  have hρ : Spec.map (CommRingCat.ofHom ρ) = w := Spec.map_preimage w
  obtain ⟨⟨_,n,rfl⟩,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers G)
    (fun k => ρ (z k))
  choose H hH using hb
  have hHk (k : Z) : algebraMap T L (H k) = algebraMap T L (G^n) * ρ (z k) := by
    rw [← Algebra.smul_def]; exact hH k
  refine ⟨G^(n+1),fun k => H k * G,?_,fun E _ e he => ?_⟩
  · intro h
    exact htG (t.isPrime.mem_of_pow_mem _ h)
  have hu : IsUnit (e G) := by
    rw [map_pow] at he
    exact (isUnit_pow_iff (Nat.succ_ne_zero n)).mp he
  let e' : L →+* E := IsLocalization.Away.lift G hu
  have he' : e'.comp (algebraMap T L) = e := IsLocalization.Away.lift_comp G hu
  refine ⟨e'.comp ρ,?_,fun k => ?_⟩
  · rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc,hρ,hw,← Category.assoc,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,he']
  · have h := congrArg e' (hHk k)
    have h1 (x : T) : e' (algebraMap T L x) = e x := RingHom.congr_fun he' x
    rw [map_mul,h1,h1] at h
    rw [map_mul,h,pow_succ,map_mul]
    change e' (ρ (z k)) * _ = _
    ring

variable {K S R : Type} [Field K] [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]

noncomputable def ev (R : Type) [CommRing R] [Algebra K R] (y : S →ₐ[K] K) : R ⊗[K] S →ₐ[K] R :=
  Algebra.TensorProduct.productMap (AlgHom.id K R) ((Algebra.ofId K R).comp y)

theorem ev_tmul (y : S →ₐ[K] K) (r : R) (s : S) : ev R y (r ⊗ₜ s) = r * algebraMap K R (y s) := rfl

theorem ev_family (a : R ⊗[K] S) : (fun y : S →ₐ[K] K => ev R y a) ∈ families K S R := by
  induction a with
  | zero =>
    have h : (fun y : S →ₐ[K] K => ev R y (0 : R ⊗[K] S)) = 0 := by funext y; simp
    rw [h]; exact (families K S R).zero_mem
  | tmul r s => exact (families K S R).smul_mem r (val_mem s)
  | add a b ha hb =>
    have h : (fun y : S →ₐ[K] K => ev R y (a+b)) = (fun y => ev R y a) + (fun y => ev R y b) := by
      funext y; simp
    rw [h]; exact (families K S R).add_mem ha hb

theorem ev_dense (hd : ∀ x : S, x ≠ 0 → ∃ y : S →ₐ[K] K, y x ≠ 0) (a : R ⊗[K] S) (ha : a ≠ 0) :
    ∃ y : S →ₐ[K] K, ev R y a ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K R
  let u := TensorProduct.equivFinsuppOfBasisLeft (N := S) b
  have hu : u a ≠ 0 := (map_ne_zero_iff u u.injective).mpr ha
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hu
  obtain ⟨y,hy⟩ := hd _ hi
  refine ⟨y,fun h => hy ?_⟩
  have hh : ∀ a : R ⊗[K] S, y (u a i) = b.repr (ev R y a) i := by
    intro a
    induction a with
    | zero => simp
    | tmul r s =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,ev_tmul,mul_comm,
        ← Algebra.smul_def,map_smul,map_smul]
      simp [mul_comm]
    | add a b ha hb => simp only [map_add,Finsupp.add_apply,ha,hb]
  rw [hh,h,map_zero,Finsupp.zero_apply]

end MO364658.Trans

namespace MO364658.Trans
open MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
noncomputable section
variable {K : Type} [Field K]

abbrev sp (K R : Type) [Field K] [CommRing R] [Algebra K R] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R)))

def spm {R R' : Type} [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R'] (u : R →ₐ[K] R') :
    sp K R' ⟶ sp K R :=
  Over.homMk (Spec.map (CommRingCat.ofHom u.toRingHom)) (by
    dsimp
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    congr 2
    exact u.comp_algebraMap)

theorem spm_left {R R' : Type} [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R'] (u : R →ₐ[K] R') :
    (spm u).left = Spec.map (CommRingCat.ofHom u.toRingHom) := rfl

theorem spm_comp {R R' R'' : Type} [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R']
    [CommRing R''] [Algebra K R''] (u : R →ₐ[K] R') (v : R' →ₐ[K] R'') :
    spm (v.comp u) = spm v ≫ spm u := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left,spm_left,spm_left,spm_left,← Spec.map_comp]
  rfl

theorem spm_id {R : Type} [CommRing R] [Algebra K R] : spm (AlgHom.id K R) = 𝟙 (sp K R) := by
  apply Over.OverMorphism.ext
  rw [spm_left]
  exact Spec.map_id _

def str (A : Over (Spec (.of K))) : A ⟶ sp K K := Over.homMk A.hom (by
  dsimp
  exact (congrArg (A.hom ≫ ·) (Spec.map_id _)).trans (Category.comp_id _))

theorem to_point {A : Over (Spec (.of K))} (a b : A ⟶ sp K K) : a = b := by
  apply Over.OverMorphism.ext
  have ha := Over.w a
  have hb := Over.w b
  have he : (sp K K).hom = 𝟙 _ := by
    exact Spec.map_id _
  rw [he,Category.comp_id] at ha hb
  exact ha.trans hb.symm

variable (A : Over (Spec (.of K))) [GrpObj A]

def tr (c : sp K K ⟶ A) : A ⟶ A := 𝟙 A * (str A ≫ c)

variable {A}
theorem comp_tr {T : Over (Spec (.of K))} (a : T ⟶ A) (c : sp K K ⟶ A) :
    a ≫ tr A c = a * (str T ≫ c) := by
  rw [tr,MonObj.comp_mul,Category.comp_id,← Category.assoc,to_point (a ≫ str A) (str T)]

theorem tr_tr (c d : sp K K ⟶ A) (h : c * d = 1) : tr A c ≫ tr A d = 𝟙 A := by
  rw [comp_tr,tr,_root_.mul_assoc,← MonObj.comp_mul,h,MonObj.comp_one,_root_.mul_one]

instance tr_iso (c : sp K K ⟶ A) : IsIso (tr A c) :=
  ⟨tr A c⁻¹,tr_tr _ _ (mul_inv_cancel _),tr_tr _ _ (inv_mul_cancel _)⟩

variable {S R : Type} [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] (i : sp K S ⟶ A)

def joint (r : sp K R ⟶ A) : sp K (R ⊗[K] S) ⟶ A :=
  (spm Algebra.TensorProduct.includeLeft ≫ r) * (spm Algebra.TensorProduct.includeRight ≫ i)

theorem ev_joint (r : sp K R ⟶ A) (y : S →ₐ[K] K) :
    spm (ev R y) ≫ joint i r = r ≫ tr A (spm y ≫ i) := by
  rw [joint,MonObj.comp_mul,comp_tr,← Category.assoc,← Category.assoc,← spm_comp,← spm_comp]
  have h1 : (ev R y).comp Algebra.TensorProduct.includeLeft = AlgHom.id K R :=
    Algebra.TensorProduct.productMap_left _ _
  have h2 : (ev R y).comp Algebra.TensorProduct.includeRight = (Algebra.ofId K R).comp y :=
    Algebra.TensorProduct.productMap_right _ _
  rw [h1,h2,spm_id,Category.id_comp,spm_comp,to_point (str (sp K R)) (spm (Algebra.ofId K R)),
    Category.assoc]

end
end MO364658.Trans

namespace MO364658.Trans
open MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
noncomputable section
variable {K : Type} [Field K] {A : Over (Spec (.of K))} [GrpObj A]
    {S : Type} [CommRing S] [Algebra K S] (i : sp K S ⟶ A)

theorem one_range {T : Over (Spec (.of K))} {V : Set A.left} (hη : Set.range η[A].left ⊆ V) (t : T.left) :
    (1 : T ⟶ A).left t ∈ V := by
  rw [Hom.one_def,Over.comp_left]
  exact hη ⟨_,rfl⟩

theorem joint_surj {k : Type} [CommRing k] [Algebra K k] [IsOpenImmersion i.left]
    (w : (sp K k ⊗ A).left) (hw : (snd (sp K k) A).left w ∈ Set.range i.left) :
    ∃ t, (lift (spm (Algebra.TensorProduct.includeLeft : k →ₐ[K] k ⊗[K] S))
      (spm Algebra.TensorProduct.includeRight ≫ i)).left t = w := by
  let a := (sp K k).hom
  let g := (sp K S).hom
  have hi : g ≫ 𝟙 _ = i.left ≫ A.hom := by rw [Category.comp_id,Over.w]
  have h := Scheme.Pullback.range_map (f := a) (g := g) a A.hom (𝟙 _) i.left (𝟙 _)
    (by rw [Category.comp_id,Category.id_comp]) hi
  have hh : w ∈ Set.range (pullback.map a g a A.hom (𝟙 _) i.left (𝟙 _)
    (by rw [Category.comp_id,Category.id_comp]) hi) := by
    rw [h]
    exact ⟨⟨_,rfl⟩,hw⟩
  obtain ⟨t,ht⟩ := hh
  let e := pullbackSpecIso K k S
  refine ⟨e.hom t,?_⟩
  rw [← Scheme.Hom.comp_apply,← ht]
  refine congrArg (fun m : _ ⟶ pullback a A.hom => m t) ?_
  rw [Over.lift_left]
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,pullback.lift_fst,Category.comp_id]
    exact pullbackSpecIso_hom_fst K k S
  · rw [Category.assoc,pullback.lift_snd,pullback.lift_snd,Over.comp_left,← Category.assoc]
    exact congrArg (· ≫ i.left) (pullbackSpecIso_hom_snd K k S)

theorem find_point [GeometricallyIntegral A.hom] [Smooth A.hom] [IsOpenImmersion i.left]
    (hη : Set.range η[A].left ⊆ Set.range i.left)
    (hd : ∀ x : S, x ≠ 0 → ∃ y : S →ₐ[K] K, y x ≠ 0)
    {k : Type} [Field k] [Algebra K k] (r : sp K k ⟶ A) (pt : Spec (.of k)) :
    ∃ y : S →ₐ[K] K, (r ≫ tr A (spm y ≫ i)).left pt ∈ Set.range i.left := by
  let P := sp K k ⊗ A
  let m : P ⟶ A := (fst _ _ ≫ r) * snd _ _
  let O := i.left.opensRange
  let a₁ : sp K k ⟶ P := lift (𝟙 _) 1
  let a₂ : sp K k ⟶ P := lift (𝟙 _) r⁻¹
  have hP : IsIntegral P.left := by
    change IsIntegral (pullback (sp K k).hom A.hom)
    have : IsIntegral (pullback A.hom (sp K k).hom) :=
      GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
    have : Nonempty ↥(pullback (sp K k).hom A.hom) := ⟨a₁.left pt⟩
    exact isIntegral_of_isOpenImmersion (pullbackSymmetry (sp K k).hom A.hom).hom
  have h1 : a₁.left pt ∈ (snd (sp K k) A).left ⁻¹ᵁ O := by
    change (snd (sp K k) A).left (a₁.left pt) ∈ Set.range i.left
    rw [← Scheme.Hom.comp_apply,← Over.comp_left,lift_snd]
    exact one_range (T := sp K k) hη pt
  have h2 : a₂.left pt ∈ m.left ⁻¹ᵁ O := by
    change m.left (a₂.left pt) ∈ Set.range i.left
    rw [← Scheme.Hom.comp_apply,← Over.comp_left,MonObj.comp_mul,← Category.assoc,lift_fst,lift_snd,
      Category.id_comp,mul_inv_cancel]
    exact one_range (T := sp K k) hη pt
  obtain ⟨w,hw1,hw2⟩ := nonempty_preirreducible_inter ((snd (sp K k) A).left ⁻¹ᵁ O).isOpen
    (m.left ⁻¹ᵁ O).isOpen ⟨_,h1⟩ ⟨_,h2⟩
  obtain ⟨t,ht⟩ := joint_surj i w hw1
  have hJ : (joint i r).left t ∈ Set.range i.left := by
    have he : joint i r = lift (spm (Algebra.TensorProduct.includeLeft : k →ₐ[K] k ⊗[K] S))
      (spm Algebra.TensorProduct.includeRight ≫ i) ≫ m := by
      rw [MonObj.comp_mul,← Category.assoc,lift_fst,lift_snd]; rfl
    rw [he,Over.comp_left,Scheme.Hom.comp_apply,ht]
    exact hw2
  obtain ⟨_,⟨a,rfl⟩,hta,ha⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show t ∈ ((joint i r).left ⁻¹ᵁ O : Set _) from hJ) ((joint i r).left ⁻¹ᵁ O).isOpen
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hta (Ideal.zero_mem _)
  obtain ⟨y,hy⟩ := ev_dense hd a ha0
  refine ⟨y,?_⟩
  rw [← ev_joint,Over.comp_left,Scheme.Hom.comp_apply]
  apply ha
  change ev k y a ∉ pt.asIdeal
  exact fun h => pt.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_iff_ne_zero.mpr hy))

end
end MO364658.Trans

namespace MO364658.Trans
open Geo MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
noncomputable section

theorem loc_closed {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of K))
    [Smooth f] (v : X) (x : X.functionField) (hx : IsIntegral (loc v) x) : x ∈ loc v := by
  have := (normalModel_of_smooth f v).2
  let g := algebraMap (X.presheaf.stalk v) X.functionField
  have hx' : IsIntegral g.range x := hx
  obtain ⟨q,hq,hq0⟩ := hx'
  have hl : q ∈ Polynomial.lifts g.rangeRestrict := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact g.rangeRestrict_surjective _
  obtain ⟨Q,hQ,_,hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hi : IsIntegral (X.presheaf.stalk v) x := by
    refine ⟨Q,hQm,?_⟩
    rw [← hQ,Polynomial.eval₂_map] at hq0
    exact hq0
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨y,hy⟩

theorem regular_mem {S : Type} [CommRing S] {X : Scheme.{0}} [IsIntegral X] [X.IsSeparated]
    (i : Spec (.of S) ⟶ X) (g : X ⟶ X) (θ : S →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ i = X.fromSpecStalk (genericPoint X) ≫ g)
    (v : X) (hv : ∀ s, θ s ∈ loc v) : g v ∈ Set.range i := by
  let a := algebraMap (X.presheaf.stalk v) X.functionField
  have ha : Function.Injective a := IsFractionRing.injective _ _
  let e : X.presheaf.stalk v ≃+* loc v := RingEquiv.ofBijective a.rangeRestrict
    ⟨fun _ _ h => ha (congrArg Subtype.val h),a.rangeRestrict_surjective⟩
  let θ' : S →+* X.presheaf.stalk v := e.symm.toRingHom.comp (θ.codRestrict (loc v) hv)
  have hh : a.comp θ' = θ := by
    apply RingHom.ext
    intro s
    exact congrArg Subtype.val (e.apply_symm_apply (θ.codRestrict (loc v) hv s))
  let j := X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (show v ∈ Set.univ from trivial))
  have hj : j = CommRingCat.ofHom a := rfl
  have hd : IsDominant (Spec.map j) := by
    constructor
    rw [hj]
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical a).mpr
      (by rw [(RingHom.injective_iff_ker_eq_bot a).mp ha]; exact bot_le)
  have he : X.fromSpecStalk v ≫ g = Spec.map (CommRingCat.ofHom θ') ≫ i := by
    apply ext_of_isDominant (Spec.map j)
    rw [← Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,← hθ,← Category.assoc,← Spec.map_comp,
      hj,← CommRingCat.ofHom_comp,hh]
  let z : Spec (X.presheaf.stalk v) := IsLocalRing.closedPoint (X.presheaf.stalk v)
  have hz : X.fromSpecStalk v z = v := Scheme.fromSpecStalk_closedPoint
  have h1 : g (X.fromSpecStalk v z) = i (Spec.map (CommRingCat.ofHom θ') z) := by
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,he]
  rw [hz] at h1
  rw [h1]
  exact ⟨_,rfl⟩

variable {K : Type} [Field K] {A : Over (Spec (.of K))} [GrpObj A] [IsIntegral A.left]
    [GeometricallyIntegral A.hom] [Smooth A.hom]
    {S : Type} [CommRing S] [Algebra K S] (i : sp K S ⟶ A) [IsOpenImmersion i.left]

theorem theta (hη : Set.range η[A].left ⊆ Set.range i.left) (y : S →ₐ[K] K) :
    ∃ θ : S →+* A.left.functionField, Spec.map (CommRingCat.ofHom θ) ≫ i.left =
      A.left.fromSpecStalk (genericPoint A.left) ≫ (tr A (spm y ≫ i)).left := by
  let g := (tr A (spm y ≫ i)).left
  let c := (spm y ≫ i)⁻¹
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  have h0 : g (c.left pt) ∈ Set.range i.left := by
    change (tr A (spm y ≫ i)).left (c.left pt) ∈ _
    rw [← Scheme.Hom.comp_apply,← Over.comp_left,comp_tr,to_point (str (sp K K)) (𝟙 _),Category.id_comp,
      inv_mul_cancel]
    exact one_range (T := sp K K) hη pt
  have h1 : genericPoint A.left ∈ g ⁻¹ᵁ i.left.opensRange :=
    ((genericPoint_spec A.left).mem_open_set_iff (g ⁻¹ᵁ i.left.opensRange).isOpen).mpr ⟨_,trivial,h0⟩
  have hl : Set.range (A.left.fromSpecStalk (genericPoint A.left) ≫ g) ⊆ Set.range i.left := by
    rintro _ ⟨x,rfl⟩
    let z : Spec (A.left.presheaf.stalk (genericPoint A.left)) := IsLocalRing.closedPoint A.left.functionField
    have hx : x = z :=
      PrimeSpectrum.ext (((Ideal.eq_bot_or_top (K := A.left.functionField) _).resolve_right x.isPrime.ne_top).trans
        ((Ideal.eq_bot_or_top (K := A.left.functionField) _).resolve_right z.isPrime.ne_top).symm)
    have hz : A.left.fromSpecStalk (genericPoint A.left) z = genericPoint A.left := Scheme.fromSpecStalk_closedPoint
    rw [hx,Scheme.Hom.comp_apply,hz]
    exact h1
  refine ⟨(Spec.preimage (IsOpenImmersion.lift i.left _ hl)).hom,?_⟩
  exact (congrArg (· ≫ i.left) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac _ _ _)

end
end MO364658.Trans

namespace MO364658.Trans
open Geo MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct Coords
noncomputable section
variable {K : Type} [Field K] {A : Over (Spec (.of K))} [GrpObj A] [IsIntegral A.left]
    [GeometricallyIntegral A.hom] [Smooth A.hom]
    {S : Type} [CommRing S] [Algebra K S] (i : sp K S ⟶ A) [IsOpenImmersion i.left]

theorem local_at (hη : Set.range η[A].left ⊆ Set.range i.left)
    (hd : ∀ x : S, x ≠ 0 → ∃ y : S →ₐ[K] K, y x ≠ 0)
    (θ : (S →ₐ[K] K) → S →+* A.left.functionField)
    (hθ : ∀ y, Spec.map (CommRingCat.ofHom (θ y)) ≫ i.left =
      A.left.fromSpecStalk (genericPoint A.left) ≫ (tr A (spm y ≫ i)).left)
    {Z : Type} [Finite Z] (z : Z → S) (x : A.left) :
    letI := (base A.hom).toAlgebra
    Local (K := K) (fun v : A.left => loc v) (fun k y => θ y (z k)) x := by
  letI := (base A.hom).toAlgebra
  obtain ⟨_,⟨N₀,hN₀,rfl⟩,hx,_⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have hN₀ : IsAffineOpen N₀ := hN₀
  have : Nonempty N₀ := ⟨⟨x,hx⟩⟩
  let R := Γ(A.left,N₀)
  let : Algebra K R := (Spec.preimage (hN₀.fromSpec ≫ A.hom)).hom.toAlgebra
  let r : sp K R ⟶ A := Over.homMk hN₀.fromSpec (Spec.map_preimage (hN₀.fromSpec ≫ A.hom)).symm
  have hgen : Spec.map (A.left.germToFunctionField N₀) ≫ hN₀.fromSpec =
      A.left.fromSpecStalk (genericPoint A.left) :=
    hN₀.fromSpecStalk_eq_fromSpecStalk (gen_mem N₀)
  let inc : R →ₐ[K] A.left.functionField := { (A.left.germToFunctionField N₀).hom with
    commutes' := by
      intro c
      have he : Spec.preimage (hN₀.fromSpec ≫ A.hom) ≫ A.left.germToFunctionField N₀ =
          Spec.preimage (A.left.fromSpecStalk (genericPoint A.left) ≫ A.hom) := by
        apply Spec.map_injective
        rw [Spec.map_comp,Spec.map_preimage,Spec.map_preimage,← Category.assoc,hgen]
      exact congrArg (fun g => g.hom c) he }
  obtain ⟨t₀,ht₀⟩ : x ∈ Set.range hN₀.fromSpec := by rw [hN₀.range_fromSpec]; exact hx
  have : t₀.asIdeal.IsPrime := t₀.isPrime
  let k := t₀.asIdeal.ResidueField
  let ψ : R →ₐ[K] k := IsScalarTower.toAlgHom K R k
  have hψ (a : R) : ψ a = 0 ↔ a ∈ t₀.asIdeal := Ideal.algebraMap_residueField_eq_zero
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  have hpt : (spm ψ).left pt = t₀ := by
    apply PrimeSpectrum.ext
    ext a
    change ψ a ∈ pt.asIdeal ↔ _
    rw [← hψ,show pt.asIdeal = ⊥ from (Ideal.eq_bot_or_top _).resolve_right pt.isPrime.ne_top,Ideal.mem_bot]
  obtain ⟨y₀,hy₀⟩ := find_point i hη hd (spm ψ ≫ r) pt
  let t₁ := (spm (ev R y₀)).left t₀
  have ht₁ : (joint i r).left t₁ ∈ Set.range i.left := by
    have h1 : (joint i r).left t₁ = (r ≫ tr A (spm y₀ ≫ i)).left t₀ := by
      rw [← ev_joint,Over.comp_left,Scheme.Hom.comp_apply]
    rw [h1,← hpt,← Scheme.Hom.comp_apply,← Over.comp_left,← Category.assoc]
    exact hy₀
  obtain ⟨G,H,hG,hGH⟩ := present i.left (joint i r).left t₁ ht₁ z
  refine ⟨R,inferInstance,inferInstance,inc,k,inferInstance,inferInstance,ψ,fun y => ev R y G,
    fun k y => ev R y (H k),ev_family G,fun k => ev_family (H k),⟨y₀,fun h => hG ((hψ _).mp h)⟩,?_,?_⟩
  · intro j y hy
    obtain ⟨θ',h1,h2⟩ := hGH _ (inc.toRingHom.comp (ev R y).toRingHom) (isUnit_iff_ne_zero.mpr hy)
    have he : θ' = θ y := by
      have h3 : Spec.map (CommRingCat.ofHom θ') ≫ i.left = Spec.map (CommRingCat.ofHom (θ y)) ≫ i.left := by
        rw [h1,hθ,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
        have h4 := congrArg (fun m => m.left) (ev_joint i r y)
        change Spec.map (CommRingCat.ofHom (ev R y).toRingHom) ≫ (joint i r).left = _ at h4
        rw [h4,Over.comp_left,← Category.assoc]
        exact congrArg (· ≫ (tr A (spm y ≫ i)).left) hgen
      have h5 := Spec.map_injective ((cancel_mono i.left).mp h3)
      exact congrArg CommRingCat.Hom.hom h5
    have h3 := h2 j
    rw [he] at h3
    exact h3
  · intro a ha
    have hxa : x ∈ A.left.basicOpen a := by
      have h := hN₀.fromSpec_preimage_basicOpen a
      have h' : t₀ ∈ hN₀.fromSpec ⁻¹ᵁ A.left.basicOpen a := by
        rw [h]
        exact fun hh => ha ((hψ a).mpr hh)
      rw [← ht₀]
      exact h'
    refine ⟨A.left.basicOpen a,(A.left.basicOpen a).isOpen,hxa,fun v hv => ?_⟩
    have hvN := A.left.basicOpen_le a hv
    exact ⟨fun b => mem_reg.mp (germ_mem b) v hvN,(basic_iff a hvN).mp hv⟩

theorem ample_of_group [IsProper A.hom] [IsDomain S] [Algebra.FiniteType K S]
    (hη : Set.range η[A].left ⊆ Set.range i.left)
    (hd : ∀ x : S, x ≠ 0 → ∃ y : S →ₐ[K] K, y x ≠ 0) : Nonempty (Ample A.left) := by
  classical
  let := (base A.hom).toAlgebra
  have : IsAffine (sp K S).left := inferInstanceAs (IsAffine (Spec (.of S)))
  have hsep : A.left.IsSeparated := ⟨by
    rw [← terminal.comp_from A.hom]; infer_instance⟩
  obtain ⟨I,J,_,⟨D⟩⟩ := noether hd
  obtain ⟨t,ht⟩ := (inferInstance : Algebra.FiniteType K S).out
  choose θ hθ using theta i hη
  have hc (y : S →ₐ[K] K) (c : K) : θ y (algebraMap K S c) = base A.hom c := by
    have h1 := congrArg (· ≫ A.hom) (hθ y)
    simp only [Category.assoc,Over.w] at h1
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K S)) = _ at h1
    rw [← Spec.map_comp,← Spec.map_preimage (A.left.fromSpecStalk (genericPoint A.left) ≫ A.hom)] at h1
    exact congrArg (fun g => g.hom c) (Spec.map_injective h1)
  obtain ⟨s,g,hs,hg,h1,h2⟩ := D.ratio (fun v : A.left => loc v) (loc_closed A.hom)
    (fun v c => base_at A.hom v c) (fun (k : t) y => θ y k.val)
    (local_at i hη hd θ hθ (fun k : t => k.val))
  apply ample_of_family A.hom (Y := {y : S →ₐ[K] K // y s ≠ 0}) (fun y => g y.val) (fun y => hg _ y.2)
  · intro x
    obtain ⟨y₀,hy₀,N,hN,hx,h⟩ := h1 x
    exact ⟨⟨y₀,hy₀⟩,⟨N,hN⟩,hx,fun v hv y => h v hv y.val⟩
  · intro y
    have : IsIso (tr A (spm y.val ≫ i)).left :=
      inferInstanceAs (IsIso ((Over.forget _).map (tr A (spm y.val ≫ i))))
    refine ⟨(tr A (spm y.val ≫ i)).left ⁻¹ᵁ i.left.opensRange,(isAffineOpen_opensRange i.left).preimage _,
      fun v hv => ?_⟩
    have h3 := h2 y.val y.2 v (fun y' hy' => hv ⟨y',hy'⟩)
    apply regular_mem i.left _ (θ y.val) (hθ y.val) v
    intro a
    have ha : a ∈ Algebra.adjoin K (t : Set S) := by rw [ht]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact h3 ⟨a,ha⟩
    | algebraMap c => rw [hc]; exact base_at A.hom v c
    | add a b _ _ ha hb => rw [map_add]; exact (loc v).add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact (loc v).mul_mem ha hb

end
end MO364658.Trans

namespace MO364658.Trans
open Geo MonoidalCategory CartesianMonoidalCategory MonObj
variable {p : ℕ} [Fact p.Prime]

theorem group_ample (A : Over (Spec (.of ℚ_[p]))) [GrpObj A] [IsIntegral A.left]
    [GeometricallyIntegral A.hom] [Smooth A.hom] [IsProper A.hom] : Nonempty (Ample A.left) := by
  let K := ℚ_[p]
  let o : Spec (.of K) ⟶ A.left := η[A].left
  have ho : o ≫ A.hom = 𝟙 _ := Over.w _
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (o pt)) isOpen_univ
  have h : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨o pt,hx⟩⟩
  let u := Spec.preimage (h.fromSpec ≫ A.hom)
  let : Algebra K Γ(A.left,U) := u.hom.toAlgebra
  have hη : Set.range o ⊆ Set.range h.fromSpec := by
    rw [h.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z pt]
    exact hx
  let w := IsOpenImmersion.lift h.fromSpec o hη
  have hw : w ≫ h.fromSpec = o := IsOpenImmersion.lift_fac _ _ _
  have hv : u ≫ Spec.preimage w = 𝟙 _ := by
    unfold u
    rw [← Spec.preimage_comp,← Category.assoc,hw,ho,Spec.preimage_id]
  let v : Γ(A.left,U) →ₐ[K] K := { (Spec.preimage w).hom with
    commutes' := fun c => congrArg (fun g => g.hom c) hv }
  have hsm : Algebra.Smooth K Γ(A.left,U) := chart_smooth A.hom h
  let i : sp K Γ(A.left,U) ⟶ A := Over.homMk h.fromSpec (Spec.map_preimage (h.fromSpec ≫ A.hom)).symm
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion h.fromSpec)
  exact ample_of_group i hη (fun x hx => Points.dense v x hx)

end MO364658.Trans

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj in
theorem OMA.solution : type_of% @OMA.S_mo_364658.main := by
  intro p hp A hA hproper hsmooth hgeom
  have hI : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  have ho : η[A].left ≫ A.hom = 𝟙 _ := Over.w _
  have hmodel : MO364658.HasModel A.hom η[A].left :=
    MO364658.Geo.projective_model (MO364658.Trans.group_ample A).some ho
  exact hmodel
