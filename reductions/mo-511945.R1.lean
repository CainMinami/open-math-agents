import OMAStatements.S_mo_511945
import Mathlib

/-!
First reduction of MathOverflow 511945 (H³(k, ℤ) = 0 for every number field k).

H1 is the published vanishing H²(G_K, ℚ/ℤ) = 0 for number fields, in cochain form (no ℚ/ℤ type
needed): a continuous ℚ-valued 2-cochain B on G_K × G_K with finitely many values (so B is
locally constant, as cochains with discrete coefficients are) whose coboundary is integer-valued
differs from a continuous ℤ-valued 2-cochain b by the coboundary of a continuous ℚ-valued 1-cochain f.
Source: Tate duality for number fields (H³(k, ℤ) = H²(k, ℚ/ℤ) = 0), as stated in the MathOverflow
511945 comments (S. Hoffman, K. Andersen, 2026) citing Milne, Arithmetic Duality Theorems,
Corollary I.4.17.
H2 is the elementary half H³(G_K, ℚ) = 0: every continuous ℤ-valued 3-cocycle c on G_K has a
continuous ℚ-valued 2-cochain primitive B with finitely many values (c factors through a finite
quotient, and averaging over that quotient gives B).
main: H2 gives B with dB = c; dB is integer-valued, so H1 gives f : G_K → ℚ and b : G_K² → ℤ with
b = B - df, and then db = dB = c.  H1 and H2 are stated for number fields at universe 0, as the
upstream checker requires; a number field K in an arbitrary universe is first replaced by the
Type-0 field ℚ[X]/(minpoly ℚ α) (α a primitive element), and its absolute Galois group is moved
along the induced homeomorphism of Galois groups.
-/

universe u v

namespace OMA.R_mo_511945_R1

open Field
open scoped Topology

/-- Tate duality for number fields: H²(G_K, ℚ/ℤ) = 0, written with ℚ-valued cochains
(finitely many values, so that B is a cochain for the discrete topology). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (B : C(absoluteGaloisGroup K × absoluteGaloisGroup K, ℚ)),
    (Set.range B).Finite →
    (∀ g h k : absoluteGaloisGroup K, ∃ z : ℤ,
      B (h, k) - B (g * h, k) + B (g, h * k) - B (g, h) = (z : ℚ)) →
    ∃ (f : C(absoluteGaloisGroup K, ℚ))
      (b : C(absoluteGaloisGroup K × absoluteGaloisGroup K, ℤ)),
      ∀ g h : absoluteGaloisGroup K,
        (b (g, h) : ℚ) = B (g, h) - (f h - f (g * h) + f g)

/-- The elementary vanishing H³(G_K, ℚ) = 0: every continuous ℤ-valued 3-cocycle has a continuous
ℚ-valued 2-cochain primitive with finitely many values. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (c : C(absoluteGaloisGroup K × absoluteGaloisGroup K × absoluteGaloisGroup K, ℤ)),
    (∀ g h k l : absoluteGaloisGroup K,
      c (h, k, l) - c (g * h, k, l) + c (g, h * k, l) - c (g, h, k * l) + c (g, h, k) = 0) →
    ∃ B : C(absoluteGaloisGroup K × absoluteGaloisGroup K, ℚ), (Set.range B).Finite ∧
      ∀ g h k : absoluteGaloisGroup K,
        (c (g, h, k) : ℚ) = B (h, k) - B (g * h, k) + B (g, h * k) - B (g, h)

/-- Every number field `K` is isomorphic to a number field in the lowest universe: the quotient
`ℚ[X] / (minpoly ℚ α)` for a primitive element `α`. -/
lemma exists_small_model (K : Type u) [Field K] [NumberField K] :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : NumberField K₀), Nonempty (K ≃+* K₀) := by
  classical
  haveI hcz : CharZero K := NumberField.to_charZero
  haveI hfd : FiniteDimensional ℚ K := NumberField.to_finiteDimensional
  haveI : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  haveI : Algebra.IsSeparable ℚ K := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  haveI : Fact (Irreducible (minpoly ℚ α)) := ⟨minpoly.irreducible hint⟩
  have hfin : Module.Finite ℚ (AdjoinRoot (minpoly ℚ α)) :=
    (minpoly.monic hint).finite_adjoinRoot
  haveI hcz0 : CharZero (AdjoinRoot (minpoly ℚ α)) := algebraRat.charZero _
  haveI hfd0 : FiniteDimensional ℚ (AdjoinRoot (minpoly ℚ α)) := hfin
  haveI : NumberField (AdjoinRoot (minpoly ℚ α)) := ⟨⟩
  refine ⟨AdjoinRoot (minpoly ℚ α), inferInstance, inferInstance, ⟨?_⟩⟩
  have htop : Algebra.adjoin ℚ ({α} : Set K) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra (F := ℚ) (E := K) ({α} : Set K)]
    rw [hα]
    ext x
    simp
  have e1 : (⊤ : Subalgebra ℚ K) ≃ₐ[ℚ] AdjoinRoot (minpoly ℚ α) :=
    htop ▸ AlgEquiv.adjoinSingletonEquivAdjoinRootMinpoly (F := ℚ) α
  exact (Subalgebra.topEquiv (R := ℚ) (A := K)).symm.toRingEquiv.trans e1.toRingEquiv

/-- Pulling back a finite-dimensional intermediate field along a ring isomorphism of algebraic
closures that extends a field isomorphism `e`. -/
lemma preimage_fd (K : Type u) (K₀ : Type v) [Field K] [Field K₀] (e : K ≃+* K₀)
    (ψ : AlgebraicClosure K ≃+* AlgebraicClosure K₀)
    (hψ : ∀ x : K, ψ (algebraMap K (AlgebraicClosure K) x)
      = algebraMap K₀ (AlgebraicClosure K₀) (e x))
    (E₀ : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ E₀] :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ x : AlgebraicClosure K, x ∈ E ↔ ψ x ∈ E₀ := by
  classical
  let E : IntermediateField K (AlgebraicClosure K) :=
    { carrier := {x | ψ x ∈ E₀}
      inv_mem' := fun {x} hx => by
        show ψ x⁻¹ ∈ E₀
        rw [map_inv₀]
        exact E₀.inv_mem hx
      add_mem' := fun {x y} (hx : ψ x ∈ E₀) (hy : ψ y ∈ E₀) => by
        show ψ (x + y) ∈ E₀
        rw [map_add]
        exact E₀.add_mem hx hy
      zero_mem' := by
        show ψ 0 ∈ E₀
        rw [map_zero]
        exact E₀.zero_mem
      one_mem' := by
        show ψ 1 ∈ E₀
        rw [map_one]
        exact E₀.one_mem
      mul_mem' := fun {x y} (hx : ψ x ∈ E₀) (hy : ψ y ∈ E₀) => by
        show ψ (x * y) ∈ E₀
        rw [map_mul]
        exact E₀.mul_mem hx hy
      algebraMap_mem' := fun r => by
        show ψ (algebraMap K (AlgebraicClosure K) r) ∈ E₀
        rw [hψ]
        exact E₀.algebraMap_mem (e r) }
  refine ⟨E, ?_, fun x => Iff.rfl⟩
  -- view K₀ (hence AlgebraicClosure K₀ and E₀) as a K-algebra through `e`
  letI : Algebra K K₀ := RingHom.toAlgebra e.toRingHom
  have halg : ∀ c : K, (algebraMap K (AlgebraicClosure K₀)) c
      = algebraMap K₀ (AlgebraicClosure K₀) (e c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply K K₀ (AlgebraicClosure K₀)]
    simp only [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply]
    rfl
  have hE₀K : Module.Finite K E₀ := by
    have hfin₀ : Module.Finite K₀ E₀ := inferInstance
    rw [Module.finite_def, Submodule.fg_def] at hfin₀
    obtain ⟨s, hsfin, hs⟩ := hfin₀
    rw [Module.finite_def, Submodule.fg_def]
    refine ⟨s, hsfin, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hmem : ∀ y ∈ Submodule.span K₀ s,
        y ∈ Submodule.span K s := by
      intro y hy
      refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span K s)
        ?_ ?_ ?_ ?_ hy
      · intro z hz
        exact Submodule.subset_span hz
      · exact (Submodule.span K s).zero_mem
      · intro z w _ _ hz hw
        exact Submodule.add_mem _ hz hw
      · intro a z _ hz
        have hsmul : a • z = (e.symm a) • z := by
          rw [Algebra.smul_def, Algebra.smul_def]
          have hc2 : (((algebraMap K E₀) (e.symm a) : E₀) : AlgebraicClosure K₀)
              = algebraMap K (AlgebraicClosure K₀) (e.symm a) := rfl
          have h1 : (algebraMap K₀ E₀) a = (algebraMap K E₀) (e.symm a) := by
            apply Subtype.ext
            rw [IntermediateField.coe_algebraMap_apply (x := a), hc2, halg (e.symm a),
              e.apply_symm_apply]
          rw [h1]
        rw [hsmul]
        exact Submodule.smul_mem _ _ hz
    exact hmem x (by rw [hs]; trivial)
  let hlin : E →ₗ[K] E₀ :=
    { toFun := fun x => ⟨ψ x, x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun (c : K) (x : E) => by
        apply Subtype.ext
        simp only [IntermediateField.coe_smul]
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        simp only [RingHom.id_apply]
        congr 1
        rw [hψ, halg c] }
  refine FiniteDimensional.of_injective hlin ?_
  intro x y h
  apply Subtype.ext
  exact ψ.injective (congrArg Subtype.val h)

/-- The ring isomorphism of algebraic closures induced by `e` gives a homeomorphism between the
absolute Galois groups. -/
lemma transport_iso (K : Type u) (K₀ : Type v) [Field K] [Field K₀] (e : K ≃+* K₀) :
    ∃ Φ : absoluteGaloisGroup K ≃* absoluteGaloisGroup K₀,
      Continuous Φ ∧ Continuous Φ.symm := by
  classical
  let ψ : AlgebraicClosure K ≃+* AlgebraicClosure K₀ :=
    IsAlgClosure.equivOfEquiv (L := AlgebraicClosure K) (M := AlgebraicClosure K₀) e
  have hψ : ∀ x : K, ψ (algebraMap K (AlgebraicClosure K) x)
      = algebraMap K₀ (AlgebraicClosure K₀) (e x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap (L := AlgebraicClosure K) (M := AlgebraicClosure K₀) e x
  have hψs : ∀ y : K₀, ψ.symm (algebraMap K₀ (AlgebraicClosure K₀) y)
      = algebraMap K (AlgebraicClosure K) (e.symm y) := fun y =>
    IsAlgClosure.equivOfEquiv_symm_algebraMap (L := AlgebraicClosure K)
      (M := AlgebraicClosure K₀) e y
  let toAlg : absoluteGaloisGroup K → (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) := fun σ => σ
  let toAlg₀ : absoluteGaloisGroup K₀ → (AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :=
    fun σ => σ
  have toAlg_mul : ∀ a b : absoluteGaloisGroup K, toAlg (a * b) = toAlg a * toAlg b :=
    fun a b => AlgEquiv.ext fun x => rfl
  have toAlg₀_mul : ∀ a b : absoluteGaloisGroup K₀, toAlg₀ (a * b) = toAlg₀ a * toAlg₀ b :=
    fun a b => AlgEquiv.ext fun x => rfl
  have toAlg_inj : ∀ a b : absoluteGaloisGroup K, toAlg a = toAlg b → a = b :=
    fun a b h => h
  have toAlg₀_inj : ∀ a b : absoluteGaloisGroup K₀, toAlg₀ a = toAlg₀ b → a = b :=
    fun a b h => h
  let f : absoluteGaloisGroup K → absoluteGaloisGroup K₀ := fun σ =>
    AlgEquiv.ofRingEquiv (f := ψ.symm.trans ((toAlg σ).toRingEquiv.trans ψ)) (fun a => by
      show ψ (toAlg σ (ψ.symm (algebraMap K₀ (AlgebraicClosure K₀) a)))
        = algebraMap K₀ (AlgebraicClosure K₀) a
      rw [hψs, (toAlg σ).commutes, hψ, e.apply_symm_apply])
  have fact : ∀ (σ : absoluteGaloisGroup K) (x : AlgebraicClosure K₀),
      toAlg₀ (f σ) x = ψ (toAlg σ (ψ.symm x)) := by
    intro σ x
    simp [f, toAlg, toAlg₀, RingEquiv.trans_apply]
    rfl
  let g : absoluteGaloisGroup K₀ → absoluteGaloisGroup K := fun τ =>
    AlgEquiv.ofRingEquiv (f := ψ.trans ((toAlg₀ τ).toRingEquiv.trans ψ.symm)) (fun a => by
      show ψ.symm (toAlg₀ τ (ψ (algebraMap K (AlgebraicClosure K) a)))
        = algebraMap K (AlgebraicClosure K) a
      rw [hψ, (toAlg₀ τ).commutes, hψs, e.symm_apply_apply])
  have gact : ∀ (τ : absoluteGaloisGroup K₀) (x : AlgebraicClosure K),
      toAlg (g τ) x = ψ.symm (toAlg₀ τ (ψ x)) := by
    intro τ x
    simp [g, toAlg, toAlg₀, RingEquiv.trans_apply]
    rfl
  have hmul : ∀ σ₁ σ₂ : absoluteGaloisGroup K, f (σ₁ * σ₂) = f σ₁ * f σ₂ := by
    intro σ₁ σ₂
    apply toAlg₀_inj
    ext x
    calc toAlg₀ (f (σ₁ * σ₂)) x = ψ (toAlg (σ₁ * σ₂) (ψ.symm x)) := fact _ _
      _ = ψ (toAlg σ₁ (toAlg σ₂ (ψ.symm x))) := by
        simp only [toAlg_mul, AlgEquiv.mul_apply]
      _ = ψ (toAlg σ₁ (ψ.symm (ψ (toAlg σ₂ (ψ.symm x))))) := by simp
      _ = ψ (toAlg σ₁ (ψ.symm (toAlg₀ (f σ₂) x))) := by rw [← fact σ₂ x]
      _ = toAlg₀ (f σ₁) (toAlg₀ (f σ₂) x) := (fact σ₁ _).symm
      _ = toAlg₀ (f σ₁ * f σ₂) x := by simp only [toAlg₀_mul, AlgEquiv.mul_apply]
  let Φ : absoluteGaloisGroup K ≃* absoluteGaloisGroup K₀ :=
    { toFun := f
      invFun := g
      left_inv := fun σ => by
        apply toAlg_inj
        ext x
        simp only [gact, fact]
        simp
      right_inv := fun τ => by
        apply toAlg₀_inj
        ext x
        simp only [fact, gact]
        simp
      map_mul' := hmul }
  refine ⟨Φ, ?_, ?_⟩
  · refine continuous_of_tendsto_nhds_one (Φ : absoluteGaloisGroup K →* absoluteGaloisGroup K₀) ?_
    apply Filter.tendsto_def.mpr
    intro s hs
    obtain ⟨E₀, hE₀fd, hsub⟩ :=
      (krullTopology_mem_nhds_one_iff K₀ (AlgebraicClosure K₀) s).mp hs
    haveI := hE₀fd
    obtain ⟨E, hEfd, hiff⟩ := preimage_fd K K₀ e ψ hψ E₀
    haveI := hEfd
    have hopen : (E.fixingSubgroup : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) ∈
        𝓝 (1 : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
      (IntermediateField.fixingSubgroup_isOpen E).mem_nhds (by simp)
    refine Filter.mem_of_superset hopen ?_
    intro σ hσ
    have hσmem : toAlg σ ∈ E.fixingSubgroup := hσ
    simp only [IntermediateField.mem_fixingSubgroup_iff] at hσmem
    apply hsub
    change toAlg₀ (Φ σ) ∈ E₀.fixingSubgroup
    simp only [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    change toAlg₀ (f σ) x = x
    rw [fact]
    have hxE : ψ.symm x ∈ E := by
      rw [hiff, ψ.apply_symm_apply]
      exact hx
    rw [hσmem (ψ.symm x) hxE, ψ.apply_symm_apply]
  · refine continuous_of_tendsto_nhds_one
      (Φ.symm : absoluteGaloisGroup K₀ →* absoluteGaloisGroup K) ?_
    apply Filter.tendsto_def.mpr
    intro s hs
    obtain ⟨E, hEfd, hsub⟩ :=
      (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) s).mp hs
    haveI := hEfd
    obtain ⟨E₀, hE₀fd, hiff⟩ := preimage_fd K₀ K e.symm ψ.symm hψs E
    haveI := hE₀fd
    have hopen : (E₀.fixingSubgroup : Set (AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)) ∈
        𝓝 (1 : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :=
      (IntermediateField.fixingSubgroup_isOpen E₀).mem_nhds (by simp)
    refine Filter.mem_of_superset hopen ?_
    intro τ hτ
    have hτmem : toAlg₀ τ ∈ E₀.fixingSubgroup := hτ
    simp only [IntermediateField.mem_fixingSubgroup_iff] at hτmem
    apply hsub
    change toAlg (Φ.symm τ) ∈ E.fixingSubgroup
    simp only [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    change toAlg (g τ) y = y
    rw [gact]
    have hyE₀ : ψ y ∈ E₀ := by
      rw [hiff, ψ.symm_apply_apply]
      exact hy
    rw [hτmem (ψ y) hyE₀, ψ.symm_apply_apply]

theorem main : H1 → H2 → type_of% @OMA.S_mo_511945.main := by
  intro h1 h2 K _ _ c hc
  obtain ⟨K₀, hF₀, hNF₀, ⟨e⟩⟩ := exists_small_model K
  letI : Field K₀ := hF₀
  letI : NumberField K₀ := hNF₀
  obtain ⟨Φ, hcontΦ, hcontsymm⟩ := transport_iso K K₀ e
  let σ3 : absoluteGaloisGroup K₀ ×
      absoluteGaloisGroup K₀ ×
      absoluteGaloisGroup K₀ →
      absoluteGaloisGroup K ×
      absoluteGaloisGroup K ×
      absoluteGaloisGroup K :=
    fun p => (Φ.symm p.1, Φ.symm p.2.1, Φ.symm p.2.2)
  have hσ3 : Continuous σ3 := by
    refine Continuous.prodMk (hcontsymm.comp continuous_fst) ?_
    exact Continuous.prodMk ((hcontsymm.comp continuous_fst).comp continuous_snd)
      ((hcontsymm.comp continuous_snd).comp continuous_snd)
  let c₀ : C(absoluteGaloisGroup K₀ ×
      absoluteGaloisGroup K₀ ×
      absoluteGaloisGroup K₀, ℤ) :=
    ⟨fun p => c (σ3 p), c.continuous.comp hσ3⟩
  have hc₀app : ∀ g h k : absoluteGaloisGroup K₀,
      c₀ (g, h, k) = c (Φ.symm g, Φ.symm h, Φ.symm k) := fun g h k => rfl
  have hc₀ : ∀ g h k l : absoluteGaloisGroup K₀,
      c₀ (h, k, l) - c₀ (g * h, k, l) + c₀ (g, h * k, l) - c₀ (g, h, k * l)
        + c₀ (g, h, k) = 0 := by
    intro g h k l
    have hh := hc (Φ.symm g) (Φ.symm h) (Φ.symm k) (Φ.symm l)
    rw [hc₀app, hc₀app, hc₀app, hc₀app, hc₀app, map_mul, map_mul, map_mul]
    exact hh
  obtain ⟨B₀, hfin₀, hB₀⟩ := h2 K₀ c₀ hc₀
  obtain ⟨B, hBdef, hB⟩ : ∃ B : C(absoluteGaloisGroup K ×
      absoluteGaloisGroup K, ℚ),
      (∀ g h : absoluteGaloisGroup K, B (g, h) = B₀ (Φ g, Φ h)) ∧
      (∀ g h k : absoluteGaloisGroup K,
        (c (g, h, k) : ℚ) = B (h, k) - B (g * h, k) + B (g, h * k) - B (g, h)) := by
    refine ⟨⟨fun p => B₀ (Φ p.1, Φ p.2),
      B₀.continuous.comp (Continuous.prodMk (hcontΦ.comp continuous_fst)
        (hcontΦ.comp continuous_snd))⟩, fun g h => rfl, ?_⟩
    intro g h k
    have hh := hB₀ (Φ g) (Φ h) (Φ k)
    have h1' : c₀ (Φ g, Φ h, Φ k) = c (g, h, k) := by
      rw [hc₀app, Φ.symm_apply_apply, Φ.symm_apply_apply, Φ.symm_apply_apply]
    refine (congrArg (fun z : ℤ => (z : ℚ)) h1').symm.trans ?_
    change (c₀ (Φ g, Φ h, Φ k) : ℚ)
      = B₀ (Φ h, Φ k) - B₀ (Φ (g * h), Φ k) + B₀ (Φ g, Φ (h * k)) - B₀ (Φ g, Φ h)
    rw [map_mul, map_mul]
    exact hh
  obtain ⟨f₀, b₀, hb₀⟩ := h1 K₀ B₀ hfin₀ (fun g h k => ⟨c₀ (g, h, k), (hB₀ g h k).symm⟩)
  obtain ⟨fK, hfK⟩ : ∃ fK : C(absoluteGaloisGroup K, ℚ),
      ∀ g, fK g = f₀ (Φ g) :=
    ⟨⟨fun g => f₀ (Φ g), f₀.continuous.comp hcontΦ⟩, fun g => rfl⟩
  obtain ⟨bK, hbK⟩ : ∃ bK : C(absoluteGaloisGroup K ×
      absoluteGaloisGroup K, ℤ),
      ∀ g h : absoluteGaloisGroup K,
        (bK (g, h) : ℚ) = B (g, h) - (fK h - fK (g * h) + fK g) := by
    refine ⟨⟨fun p => b₀ (Φ p.1, Φ p.2),
      b₀.continuous.comp (Continuous.prodMk (hcontΦ.comp continuous_fst)
        (hcontΦ.comp continuous_snd))⟩, ?_⟩
    intro g h
    have hh := hb₀ (Φ g) (Φ h)
    have hfh : f₀ (Φ (g * h)) = f₀ (Φ g * Φ h) := by rw [map_mul]
    rw [hBdef g h, hfK h, hfK g, hfK (g * h), hfh]
    exact hh
  refine ⟨bK, fun g h k => ?_⟩
  apply Int.cast_injective (α := ℚ)
  have hdist : ∀ a b c' d : ℤ, (((a - b + c' - d : ℤ)) : ℚ)
      = (a : ℚ) - (b : ℚ) + (c' : ℚ) - (d : ℚ) := by
    intro a b c' d
    push_cast
    ring
  rw [hdist]
  rw [hbK h k, hbK (g * h) k, hbK g (h * k), hbK g h, hB g h k, ← mul_assoc g h k]
  ring

end OMA.R_mo_511945_R1
