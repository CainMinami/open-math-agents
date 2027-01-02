import OMAStatements.S_wpc_syz_conjecture_c2
import Mathlib

/-!
Proof of wpc-syz-conjecture-c2. Source of the argument: the semi-flat (T-duality) picture of Strominger, Yau and
Zaslow, https://arxiv.org/abs/hep-th/9606040, for Abelian varieties, the case named as known in
https://en.wikipedia.org/wiki/SYZ_conjecture. The write-up is our own.

Idea. The polarisation is an integral symplectic form on the lattice. A maximal isotropic sublattice is its own
orthogonal, so it has rank n and its quotient is torsion free; this gives a lattice basis whose first n vectors span a
rational Lagrangian subspace L. The last n coordinates modulo 1 give the fibration over the torus B = (ℝ/ℤ)ⁿ, with fibres
the translates of L / (L ∩ Λ). The holomorphic volume form restricted to L is a multiple of the determinant, so its phase
is constant and the fibres are special. For the mirror replace the first n basis vectors by their dual basis in L for
the Kähler metric and keep the other n vectors, the Kähler form and the volume form.
-/

namespace OMA.SYZ2

open OMA.S_wpc_syz_conjecture_c2 Module Submodule
open scoped ContDiff

variable {n : ℕ}

/-- The index type of an adapted basis: first the directions of the fibre, then those of the base. -/
abbrev Ix (n : ℕ) := Fin n ⊕ Fin n

lemma finrank_Cn : finrank ℝ (Cn n) = n + n := by
  have h := finrank_mul_finrank ℝ ℂ (Cn n)
  rw [Complex.finrank_real_complex] at h
  have h2 : finrank ℂ (Cn n) = n := by simp
  omega

lemma omega_swap (X : CalabiYauTorus n) (v w : Cn n) : X.omega v w = - X.omega w v := by
  have h := X.omega_self (v + w)
  simp only [map_add, LinearMap.add_apply, X.omega_self] at h
  linarith

lemma metric_symm (X : CalabiYauTorus n) (v w : Cn n) : X.metric v w = X.metric w v := by
  unfold CalabiYauTorus.metric
  rw [← X.omega_I v, omega_swap X w, smul_smul, Complex.I_mul_I]
  simp

/-- An alternating form that vanishes on a set vanishes on its real span. -/
lemma isotropic_span (X : CalabiYauTorus n) (s : Set (Cn n)) (h : ∀ x ∈ s, ∀ y ∈ s, X.omega x y = 0) :
    ∀ x ∈ span ℝ s, ∀ y ∈ span ℝ s, X.omega x y = 0 := by
  have h1 : ∀ x ∈ s, ∀ y ∈ span ℝ s, X.omega x y = 0 := by
    intro x hx y hy
    have : span ℝ s ≤ LinearMap.ker (X.omega x) := span_le.2 fun z hz => h x hx z hz
    exact this hy
  intro x hx y hy
  have : span ℝ s ≤ LinearMap.ker (X.omega.flip y) := span_le.2 fun z hz => h1 z hz y hy
  exact this hx

/-- Multiplication by `i` as a real linear equivalence. -/
noncomputable def Jm (n : ℕ) : Cn n ≃ₗ[ℝ] Cn n :=
  LinearEquiv.ofInjectiveEndo
    ({ toFun := fun v => Complex.I • v
       map_add' := fun v w => smul_add _ v w
       map_smul' := fun r v => smul_comm _ _ _ } : Cn n →ₗ[ℝ] Cn n)
    (fun v w h => smul_right_injective (Cn n) Complex.I_ne_zero h)

lemma Jm_apply (v : Cn n) : Jm n v = Complex.I • v := rfl

/-- An isotropic real subspace has dimension at most `n`. -/
lemma finrank_isotropic (X : CalabiYauTorus n) (L : Submodule ℝ (Cn n))
    (h : ∀ x ∈ L, ∀ y ∈ L, X.omega x y = 0) : finrank ℝ L ≤ n := by
  have hd : Disjoint L (L.map (Jm n : Cn n →ₗ[ℝ] Cn n)) := by
    rw [Submodule.disjoint_def]
    rintro x hx ⟨y, hy, rfl⟩
    by_contra hne
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hne
    have := X.omega_pos y hy0
    have h2 := h y hy _ hx
    simp only [LinearEquiv.coe_coe, Jm_apply] at h2
    linarith
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hd
  rw [LinearEquiv.finrank_map_eq, finrank_Cn] at h1
  omega

/-- A maximal isotropic sublattice of a polarised lattice gives a basis adapted to a rational Lagrangian subspace. -/
lemma exists_adapted_basis (X : CalabiYauTorus n) (hX : X.IsPolarised) :
    ∃ β : Basis (Ix n) ℝ (Cn n), X.lattice = span ℤ (Set.range β) ∧
      ∀ i j, X.omega (β (Sum.inl i)) (β (Sum.inl j)) = 0 := by
  obtain ⟨c, hc, hint⟩ := hX
  have := X.discrete
  have : IsZLattice ℝ X.lattice := ⟨X.spans⟩
  have hrk : finrank ℤ X.lattice = n + n := by rw [ZLattice.rank ℝ, finrank_Cn]
  -- a maximal isotropic submodule
  obtain ⟨M, hM, hmax⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℤ X.lattice)
    {M : Submodule ℤ X.lattice | ∀ x ∈ M, ∀ y ∈ M, X.omega (x : Cn n) (y : Cn n) = 0}
    ⟨⊥, fun x hx y _ => by rw [(Submodule.mem_bot ℤ).1 hx]; simp⟩
  have hperp : ∀ x : X.lattice, (∀ y ∈ M, X.omega (x : Cn n) (y : Cn n) = 0) → x ∈ M := by
    intro x hx
    by_contra hxM
    apply hmax (M ⊔ span ℤ {x})
    · intro a ha b hb
      obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 ha2
      obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.1 hb2
      have e1 := hM a1 ha1 b1 hb1
      have e2 := hx b1 hb1
      have e3 : X.omega (a1 : Cn n) (x : Cn n) = 0 := by rw [omega_swap, hx a1 ha1, neg_zero]
      simp [e1, e2, e3, X.omega_self]
    · refine lt_of_le_of_ne le_sup_left fun h => hxM ?_
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  -- rank of `M` is at most `n`
  have hrM : finrank ℤ M ≤ n := by
    let s : Set (Cn n) := (M.map X.lattice.subtype : Submodule ℤ (Cn n))
    have hs : span ℤ s = M.map X.lattice.subtype := Submodule.span_eq _
    have hle : span ℤ s ≤ X.lattice := by rw [hs]; exact Submodule.map_subtype_le _ _
    have hdisc : DiscreteTopology (span ℤ s) :=
      DiscreteTopology.of_subset (s := (X.lattice : Set (Cn n))) X.discrete hle
    have h1 := Real.finrank_eq_int_finrank_of_discrete hdisc
    rw [Set.finrank, Set.finrank, hs,
      ← (Submodule.equivMapOfInjective X.lattice.subtype Subtype.val_injective M).finrank_eq] at h1
    rw [← h1]
    apply finrank_isotropic X
    apply isotropic_span
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hM x hx y hy
  -- the map `x ↦ ω(x, ·)` on `M`
  let bM0 : Basis (Fin (finrank ℤ M)) ℤ M := finBasis ℤ M
  let Φ : X.lattice →ₗ[ℤ] (Fin (finrank ℤ M) → ℝ) :=
    { toFun := fun x i => X.omega (x : Cn n) (bM0 i : X.lattice)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun r x => by ext i; simp }
  have hker : LinearMap.ker Φ = M := by
    ext x
    constructor
    · intro hx
      apply hperp
      intro y hy
      have hx' : ∀ i, X.omega (x : Cn n) (bM0 i : X.lattice) = 0 := fun i => congrFun hx i
      have hy' := congrArg (X.lattice.subtype ∘ₗ M.subtype) (bM0.sum_repr ⟨y, hy⟩)
      rw [map_sum] at hy'
      have hy2 : (y : Cn n) = ∑ i, (bM0.repr ⟨y, hy⟩) i • ((bM0 i : X.lattice) : Cn n) := by
        rw [← show (X.lattice.subtype ∘ₗ M.subtype) ⟨y, hy⟩ = (y : Cn n) from rfl, ← hy']
        rfl
      rw [hy2, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, hx' i, smul_zero]
    · intro hx
      ext i
      exact hM x hx _ (bM0 i).2
  have hrange : finrank ℤ (LinearMap.range Φ) ≤ finrank ℤ M := by
    let T : Submodule ℤ (Fin (finrank ℤ M) → ℝ) := span ℤ (Set.range fun i => Pi.single i c)
    have hT : finrank ℤ T ≤ finrank ℤ M := by
      have := finrank_range_le_card (R := ℤ) (fun i : Fin (finrank ℤ M) => (Pi.single i c : Fin (finrank ℤ M) → ℝ))
      simpa [Set.finrank] using this
    have hle : LinearMap.range Φ ≤ T := by
      rintro _ ⟨x, rfl⟩
      choose m hm using fun i => hint x x.2 (bM0 i : X.lattice) (bM0 i : X.lattice).2
      have : Φ x = ∑ i, m i • (Pi.single i c : Fin (finrank ℤ M) → ℝ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hm]
        simp [mul_comm]
      rw [this]
      exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
    have : Module.Finite ℤ T := Module.Finite.span_of_finite ℤ (Set.finite_range _)
    exact (Submodule.finrank_mono hle).trans hT
  have hq1 : finrank ℤ (X.lattice ⧸ M) = finrank ℤ (LinearMap.range Φ) := by
    rw [← Φ.quotKerEquivRange.finrank_eq, hker]
  have hq2 := Submodule.finrank_quotient_add_finrank M
  have hMn : finrank ℤ M = n := by omega
  have hQn : finrank ℤ (X.lattice ⧸ M) = n := by omega
  have : Module.Free ℤ (X.lattice ⧸ M) := by
    rw [← hker]
    exact Module.Free.of_equiv Φ.quotKerEquivRange.symm
  let bM : Basis (Fin n) ℤ M := finBasisOfFinrankEq ℤ M hMn
  let bQ : Basis (Fin n) ℤ (X.lattice ⧸ M) := finBasisOfFinrankEq ℤ _ hQn
  let b := Basis.sumQuot bM bQ
  refine ⟨b.ofZLatticeBasis ℝ X.lattice, (b.ofZLatticeBasis_span ℝ).symm, fun i j => ?_⟩
  rw [Basis.ofZLatticeBasis_apply, Basis.ofZLatticeBasis_apply, Basis.sumQuot_inl, Basis.sumQuot_inl]
  exact hM _ (bM i).2 _ (bM j).2

/-! ### The torus in coordinates -/

section coords

variable (X : CalabiYauTorus n) (β : Basis (Ix n) ℝ (Cn n)) (hβ : X.lattice = span ℤ (Set.range β))

lemma mem_lattice_iff {X : CalabiYauTorus n} {β : Basis (Ix n) ℝ (Cn n)}
    (hβ : X.lattice = span ℤ (Set.range β)) (v : Cn n) :
    v ∈ X.lattice ↔ ∀ k, ∃ m : ℤ, β.repr v k = m := by
  rw [hβ, Basis.mem_span_iff_repr_mem]
  simp [eq_comm]

/-- The coordinates modulo `1`, upstairs. -/
noncomputable def co (β : Basis (Ix n) ℝ (Cn n)) : Cn n →+ (Ix n → UnitAddCircle) where
  toFun v k := (β.repr v k : ℝ)
  map_zero' := by ext k; simp
  map_add' v w := by ext k; simp

lemma coe_eq_zero (x : ℝ) : (x : UnitAddCircle) = 0 ↔ ∃ m : ℤ, x = m := by
  rw [AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

lemma co_openQuotient (β : Basis (Ix n) ℝ (Cn n)) : IsOpenQuotientMap (co β) := by
  have h1 : IsOpenQuotientMap (Pi.map (fun (_ : Ix n) (x : ℝ) => (x : UnitAddCircle))) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have h2 := h1.comp β.equivFunL.toHomeomorph.isOpenQuotientMap
  exact h2

include hβ in
lemma co_ker (v : Cn n) : co β v = 0 ↔ v ∈ X.lattice := by
  rw [mem_lattice_iff hβ, funext_iff]
  exact forall_congr' fun k => coe_eq_zero _

/-- The torus is homeomorphic to `(ℝ/ℤ)^(2n)` by the coordinates modulo `1`. -/
noncomputable def coH : X.Space ≃ₜ (Ix n → UnitAddCircle) :=
  (Equiv.ofBijective (QuotientAddGroup.lift X.lattice.toAddSubgroup (co β)
      (fun v hv => (co_ker X β hβ v).2 hv)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective a
      exact (QuotientAddGroup.eq_zero_iff v).2 ((co_ker X β hβ v).1 ha)
    · intro y
      obtain ⟨v, rfl⟩ := (co_openQuotient β).surjective y
      exact ⟨QuotientAddGroup.mk v, rfl⟩)).toHomeomorphOfContinuousOpen
    (by
      refine continuous_quot_lift _ (co_openQuotient β).continuous)
    (by
      intro U hU
      have : (QuotientAddGroup.lift X.lattice.toAddSubgroup (co β)
          (fun v hv => (co_ker X β hβ v).2 hv)) '' U = co β '' (QuotientAddGroup.mk ⁻¹' U) := by
        ext y
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective a
          exact ⟨v, ha, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨_, hv, rfl⟩
      change IsOpen ((QuotientAddGroup.lift X.lattice.toAddSubgroup (co β)
          (fun v hv => (co_ker X β hβ v).2 hv)) '' U)
      rw [this]
      exact (co_openQuotient β).isOpenMap _ (hU.preimage continuous_quotient_mk'))

lemma coH_proj (v : Cn n) : coH X β hβ (X.proj v) = co β v := rfl

/-- Base coordinates first, fibre coordinates second. -/
noncomputable def triv : X.Space ≃ₜ (Fin n → UnitAddCircle) × (Fin n → UnitAddCircle) :=
  ((coH X β hβ).trans Homeomorph.sumArrowHomeomorphProdArrow).trans (Homeomorph.prodComm _ _)

/-- The fibration: the base coordinates modulo `1`. -/
noncomputable def fib (x : X.Space) : UnitAddTorus (Fin n) := (triv X β hβ x).1

lemma fib_proj (v : Cn n) (j : Fin n) : fib X β hβ (X.proj v) j = ((β.repr v (Sum.inr j) : ℝ) : UnitAddCircle) := rfl

/-- The global trivialisation of the fibration. -/
noncomputable def trivialization : Bundle.Trivialization (UnitAddTorus (Fin n)) (fib X β hβ) where
  toOpenPartialHomeomorph := (triv X β hβ).toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun := fun p _ => rfl

/-- The directions of the fibres. -/
noncomputable def fibDir (β : Basis (Ix n) ℝ (Cn n)) : Submodule ℝ (Cn n) := span ℝ (Set.range fun i => β (Sum.inl i))

lemma mem_fibDir (v : Cn n) : v ∈ fibDir β ↔ ∀ j, β.repr v (Sum.inr j) = 0 := by
  constructor
  · intro hv j
    have : fibDir β ≤ LinearMap.ker ((Finsupp.lapply (Sum.inr j)) ∘ₗ (β.repr : Cn n →ₗ[ℝ] (Ix n →₀ ℝ))) := by
      refine span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      simp
    exact this hv
  · intro h
    rw [← β.sum_repr v, Fintype.sum_sum_type]
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

lemma fib_eq_iff (v w : Cn n) :
    fib X β hβ (X.proj v) = fib X β hβ (X.proj w) ↔ ∀ j, ∃ m : ℤ, β.repr (v - w) (Sum.inr j) = m := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [fib_proj, fib_proj, ← sub_eq_zero, ← AddCircle.coe_sub, coe_eq_zero]
  simp

lemma fibre_eq (x : Cn n) :
    fib X β hβ ⁻¹' {fib X β hβ (X.proj x)} = X.proj '' {z | z - x ∈ fibDir β} := by
  ext y
  obtain ⟨z, rfl⟩ : ∃ z, X.proj z = y := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    obtain h := (fib_eq_iff X β hβ z x).1 h
    choose m hm using h
    refine ⟨z - ∑ j, m j • β (Sum.inr j), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, mem_fibDir]
      intro j
      have h1 := hm j
      simp only [map_sub, Finsupp.sub_apply] at h1 ⊢
      have : β.repr (∑ j, m j • β (Sum.inr j)) (Sum.inr j) = m j := by
        simp [Finsupp.single_apply]
      rw [this]; linarith
    · refine (QuotientAddGroup.eq).2 ?_
      have : ∑ j, m j • β (Sum.inr j) ∈ X.lattice := by
        rw [hβ]
        exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨_, rfl⟩)
      simpa using this
  · rintro ⟨w, hw, hwz⟩
    rw [← hwz]
    refine (fib_eq_iff X β hβ w x).2 fun j => ⟨0, ?_⟩
    rw [(mem_fibDir β _).1 hw j]
    simp

end coords

/-- The linear parametrisation of the fibre directions. -/
noncomputable def par (β : Basis (Ix n) ℝ (Cn n)) : En n →ₗ[ℝ] Cn n where
  toFun t := ∑ i, t i • β (Sum.inl i)
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r t := by simp [Finset.smul_sum, smul_smul]

lemma par_repr_inl (β : Basis (Ix n) ℝ (Cn n)) (t : En n) (i : Fin n) : β.repr (par β t) (Sum.inl i) = t i := by
  simp [par, Finsupp.single_apply]

lemma par_repr_inr (β : Basis (Ix n) ℝ (Cn n)) (t : En n) (i : Fin n) : β.repr (par β t) (Sum.inr i) = 0 := by
  simp [par]

lemma par_inj (β : Basis (Ix n) ℝ (Cn n)) : Function.Injective (par β) := by
  intro s t h
  ext i
  rw [← par_repr_inl β s, ← par_repr_inl β t, h]

lemma par_mem (β : Basis (Ix n) ℝ (Cn n)) (t : En n) : par β t ∈ fibDir β := by
  change ∑ i, t i • β (Sum.inl i) ∈ fibDir β
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

lemma par_surj (β : Basis (Ix n) ℝ (Cn n)) (v : Cn n) (hv : v ∈ fibDir β) : ∃ t, par β t = v := by
  refine ⟨WithLp.toLp 2 fun i => β.repr v (Sum.inl i), ?_⟩
  apply β.repr.injective
  ext k
  rcases k with i | j
  · rw [par_repr_inl]
  · rw [par_repr_inr, (mem_fibDir β v).1 hv]

/-- Any real alternating `n`-form with complex values on `ℝⁿ` whose value on the standard frame is real is real. -/
lemma im_zero (F : (En n) [⋀^Fin n]→ₗ[ℝ] ℝ) (e : Basis (Fin n) ℝ (En n)) (h : F e = 0) (u : Fin n → En n) :
    F u = 0 := by
  rw [F.eq_smul_basis_det e, h]
  simp

lemma isSLag (X : CalabiYauTorus n) (β : Basis (Ix n) ℝ (Cn n)) (hβ : X.lattice = span ℤ (Set.range β))
    (hiso : ∀ i j, X.omega (β (Sum.inl i)) (β (Sum.inl j)) = 0) (b : UnitAddTorus (Fin n)) :
    X.IsSpecialLagrangian (Complex.arg (X.Omega fun i => β (Sum.inl i))) (fib X β hβ ⁻¹' {b}) := by
  have hcont : Continuous (fib X β hβ) := continuous_fst.comp (triv X β hβ).continuous
  refine ⟨isClosed_singleton.preimage hcont, fun x hx => ?_⟩
  have hx : fib X β hβ (X.proj x) = b := hx
  have hL := isotropic_span X (Set.range fun i => β (Sum.inl i))
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hiso i j)
  let A : En n →L[ℝ] Cn n := LinearMap.toContinuousLinearMap (par β)
  have hA : ∀ t, A t = par β t := fun t => rfl
  have hfd : ∀ t, fderiv ℝ (fun t => x + A t) t = A := by
    intro t
    rw [fderiv_const_add, A.fderiv]
  refine ⟨Set.univ, {v | ∀ j, |β.repr (v - x) (Sum.inr j)| < 1}, fun t => x + A t, isOpen_univ, trivial,
    ?_, by simp, ?_, ?_, ?_, ?_⟩
  · simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun j => ?_
    have : Continuous fun v : Cn n => β.repr (v - x) (Sum.inr j) :=
      (continuous_apply (Sum.inr j)).comp (β.equivFunL.continuous.comp (continuous_id.sub continuous_const))
    exact isOpen_lt this.abs continuous_const
  · exact (contDiff_const.add A.contDiff).contDiffOn
  · have h1 : Topology.IsEmbedding A :=
      (LinearMap.isClosedEmbedding_of_injective (f := par β) (LinearMap.ker_eq_bot.2 (par_inj β))).isEmbedding
    have h2 : Topology.IsEmbedding (fun t => x + A t) := (Homeomorph.addLeft x).isEmbedding.comp h1
    exact h2.comp Topology.IsEmbedding.subtypeVal
  · ext z
    constructor
    · rintro ⟨t, -, rfl⟩
      refine ⟨fun j => ?_, ?_⟩
      · simp [hA, par_repr_inr]
      · change fib X β hβ (X.proj _) = b
        rw [← hx, fib_eq_iff]
        intro j
        exact ⟨0, by simp [hA, par_repr_inr]⟩
    · rintro ⟨hz1, hz2⟩
      have hz2 : fib X β hβ (X.proj z) = b := hz2
      rw [← hx, fib_eq_iff] at hz2
      have hmem : z - x ∈ fibDir β := by
        rw [mem_fibDir]
        intro j
        obtain ⟨m, hm⟩ := hz2 j
        have h3 := hz1 j
        rw [hm] at h3 ⊢
        have : |m| < 1 := by exact_mod_cast h3
        rw [Int.abs_lt_one_iff] at this
        simp [this]
      obtain ⟨t, ht⟩ := par_surj β _ hmem
      exact ⟨t, trivial, by simp [hA, ht]⟩
  · intro t _
    rw [hfd t]
    refine ⟨par_inj β, fun u v => hL _ (par_mem β u) _ (par_mem β v), fun u => ?_⟩
    set θ := Complex.arg (X.Omega fun i => β (Sum.inl i)) with hθ
    let ℓ : ℂ →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ (LinearMap.mulLeft ℝ (Complex.exp (-(θ * Complex.I))))
    let F : (En n) [⋀^Fin n]→ₗ[ℝ] ℝ :=
      { ℓ.compMultilinearMap ((X.Omega.toMultilinearMap.restrictScalars ℝ).compLinearMap fun _ => par β) with
        map_eq_zero_of_eq' := fun u i j h hij => by
          change ℓ (X.Omega fun i => par β (u i)) = 0
          rw [X.Omega.map_eq_zero_of_eq _ (by simp only [h]) hij, map_zero] }
    have hF : ∀ u, F u = (Complex.exp (-(θ * Complex.I)) * X.Omega (fun i => par β (u i))).im := fun u => rfl
    have := im_zero F (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ?_ u
    · rw [hF] at this
      exact this
    · rw [hF]
      have h1 : (fun i => par β ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)) = fun i => β (Sum.inl i) := by
        ext1 i
        apply β.repr.injective
        ext k
        rcases k with j | j
        · rw [par_repr_inl]
          simp [Finsupp.single_apply, eq_comm]
        · rw [par_repr_inr]; simp
      rw [h1]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (X.Omega fun i => β (Sum.inl i)), ← hθ]
      rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      exact Complex.ofReal_im _

lemma isFibration (X : CalabiYauTorus n) (β : Basis (Ix n) ℝ (Cn n)) (hβ : X.lattice = span ℤ (Set.range β))
    (hiso : ∀ i j, X.omega (β (Sum.inl i)) (β (Sum.inl j)) = 0) :
    X.IsSpecialLagrangianTorusFibration (fib X β hβ) := by
  refine ⟨continuous_fst.comp (triv X β hβ).continuous, ?_, fun b => ⟨trivialization X β hβ, trivial⟩,
    _, isSLag X β hβ hiso⟩
  intro b
  exact ⟨(triv X β hβ).symm (b, 0), by simp [fib]⟩

/-! ### The mirror -/

/-- The metric as a real bilinear form. -/
noncomputable def gform (X : CalabiYauTorus n) : LinearMap.BilinForm ℝ (Cn n) :=
  X.omega.compl₂ (Jm n : Cn n →ₗ[ℝ] Cn n)

lemma gform_apply (X : CalabiYauTorus n) (v w : Cn n) : gform X v w = X.metric v w := rfl

/-- The dual basis in the fibre directions. -/
lemma exists_dual (X : CalabiYauTorus n) (β : Basis (Ix n) ℝ (Cn n)) :
    ∃ γ : Basis (Ix n) ℝ (Cn n), fibDir γ = fibDir β ∧
      ∀ u ∈ fibDir β, ∀ i, γ.repr u (Sum.inl i) = X.metric u (β (Sum.inl i)) := by
  let L := fibDir β
  have hli : LinearIndependent ℝ (fun i => β (Sum.inl i)) := β.linearIndependent.comp _ Sum.inl_injective
  let bL : Basis (Fin n) ℝ L := Basis.span hli
  have hbL : ∀ i, (bL i : Cn n) = β (Sum.inl i) := fun i => congrArg Subtype.val (Basis.span_apply hli i)
  let B : LinearMap.BilinForm ℝ L := (gform X).restrict L
  have hB0 : ∀ u v : L, B u v = X.metric u v := fun u v => rfl
  have hB : B.Nondegenerate := by
    have hk : ∀ u : L, (∀ v, B u v = 0) → u = 0 := by
      intro u hu
      by_contra hne
      have h1 := hu u
      have h2 := X.omega_pos (u : Cn n) (by simpa using hne)
      rw [hB0] at h1
      unfold CalabiYauTorus.metric at h1
      linarith
    refine ⟨hk, fun u hu => hk u fun v => ?_⟩
    rw [hB0, metric_symm, ← hB0]
    exact hu v
  let d : Basis (Fin n) ℝ L := B.dualBasis hB bL
  have hdL : span ℝ (Set.range fun i => (d i : Cn n)) = L := by
    have h1 := d.span_eq
    have h2 := congrArg (Submodule.map L.subtype) h1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h2
    exact h2
  have hli2 : LinearIndependent ℝ (Sum.elim (fun i => (d i : Cn n)) (fun j => β (Sum.inr j))) := by
    refine LinearIndependent.sum_type ?_ (β.linearIndependent.comp _ Sum.inr_injective) ?_
    · exact d.linearIndependent.map' L.subtype (Submodule.ker_subtype _)
    · rw [hdL]
      have h3 := β.linearIndependent
      rw [linearIndependent_sum] at h3
      exact h3.2.2
  let γ : Basis (Ix n) ℝ (Cn n) := basisOfLinearIndependentOfCardEqFinrank' _ hli2 (by rw [finrank_Cn]; simp)
  have hγl : ∀ i, γ (Sum.inl i) = d i := fun i => by simp [γ]
  have hdir : fibDir γ = L := by
    unfold fibDir
    simp only [hγl]
    exact hdL
  refine ⟨γ, hdir, fun u hu i => ?_⟩
  have h1 := d.sum_repr ⟨u, hu⟩
  have h2 := congrArg (Submodule.subtype L) h1
  simp only [map_sum, map_smul, Submodule.subtype_apply] at h2
  rw [← h2]
  simp only [← hγl, map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, Sum.inl.injEq]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [LinearMap.BilinForm.dualBasis_repr_apply, hB0, hbL]
  simp only [hγl, h2]

/-- The mirror torus: the same Hermitian space and volume form, with the lattice of the new basis. -/
noncomputable def mirror (X : CalabiYauTorus n) (γ : Basis (Ix n) ℝ (Cn n)) : CalabiYauTorus n where
  lattice := span ℤ (Set.range γ)
  discrete := inferInstance
  spans := ZSpan.span_top γ
  omega := X.omega
  omega_self := X.omega_self
  omega_I := X.omega_I
  omega_pos := X.omega_pos
  Omega := X.Omega
  Omega_unit := X.Omega_unit

lemma areDual (X : CalabiYauTorus n) (β γ : Basis (Ix n) ℝ (Cn n)) (hβ : X.lattice = span ℤ (Set.range β))
    (hdir : fibDir γ = fibDir β)
    (hγ : ∀ u ∈ fibDir β, ∀ i, γ.repr u (Sum.inl i) = X.metric u (β (Sum.inl i)))
    (b : UnitAddTorus (Fin n)) :
    X.AreDualTori (mirror X γ) (fib X β hβ ⁻¹' {b}) (fib (mirror X γ) γ rfl ⁻¹' {b}) := by
  obtain ⟨x', hx'⟩ : ∃ x', fib X β hβ x' = b := ⟨(triv X β hβ).symm (b, 0), by simp [fib]⟩
  obtain ⟨x, rfl⟩ : ∃ x, X.proj x = x' := QuotientAddGroup.mk_surjective x'
  obtain ⟨y', hy'⟩ : ∃ y', fib (mirror X γ) γ rfl y' = b :=
    ⟨(triv (mirror X γ) γ rfl).symm (b, 0), by simp [fib]⟩
  obtain ⟨y, rfl⟩ : ∃ y, (mirror X γ).proj y = y' := QuotientAddGroup.mk_surjective y'
  refine ⟨fibDir β, fibDir β, x, y, LinearEquiv.refl ℝ _, ?_, ?_, ?_, fun u v => rfl, fun u => ?_⟩
  · rw [← hx', fibre_eq]
  · rw [← hy']
    exact (fibre_eq (mirror X γ) γ rfl y).trans (by rw [hdir])
  · apply le_antisymm
    · exact span_le.2 Set.inter_subset_left
    · refine span_mono ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨subset_span ⟨i, rfl⟩, ?_⟩
      rw [hβ]
      exact subset_span ⟨_, rfl⟩
  · rw [LinearEquiv.refl_apply, mem_lattice_iff (X := mirror X γ) (β := γ) rfl]
    constructor
    · intro h v hv
      rw [mem_lattice_iff hβ] at hv
      choose m hm using fun i => h (Sum.inl i)
      choose k hk using fun i => hv (Sum.inl i)
      have hv0 := (mem_fibDir β (v : Cn n)).1 v.2
      refine ⟨∑ i, k i * m i, ?_⟩
      have hv1 : (v : Cn n) = ∑ i, (k i : ℝ) • β (Sum.inl i) := by
        conv_lhs => rw [← β.sum_repr (v : Cn n), Fintype.sum_sum_type]
        simp [hv0, hk]
      rw [← gform_apply, hv1, map_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, gform_apply, ← hγ u u.2, hm, smul_eq_mul]
    · intro h k
      rcases k with i | j
      · rw [hγ u u.2]
        refine h ⟨β (Sum.inl i), subset_span ⟨i, rfl⟩⟩ ?_
        change β (Sum.inl i) ∈ X.lattice
        rw [hβ]
        exact subset_span ⟨_, rfl⟩
      · refine ⟨0, ?_⟩
        rw [(mem_fibDir γ u).1 (by rw [hdir]; exact u.2)]
        simp

/-- The torus `(ℝ/ℤ)ⁿ` is a topological manifold. -/
noncomputable abbrev torusCharted (n : ℕ) : ChartedSpace (En n) (UnitAddTorus (Fin n)) :=
  IsLocalHomeomorph.chartedSpace (M := En n) (H := En n)
    (f := (fun (v : Fin n → ℝ) i => ((v i : ℝ) : UnitAddCircle)) ∘ (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph)
    (IsLocalHomeomorph.comp (fun x => by
      choose e he1 he2 using fun i => (AddCircle.isLocalHomeomorph_coe (1 : ℝ)) (x i)
      refine ⟨OpenPartialHomeomorph.pi e, fun i _ => he1 i, ?_⟩
      ext v i
      exact congrFun (he2 i) (v i)) (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isLocalHomeomorph)
    (Function.Surjective.comp (fun y => by
      choose v hv using fun i => QuotientAddGroup.mk_surjective (y i)
      exact ⟨v, funext hv⟩) (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.surjective)

end OMA.SYZ2

open OMA.SYZ2 OMA.S_wpc_syz_conjecture_c2 in
theorem OMA.solution : type_of% @OMA.S_wpc_syz_conjecture_c2.main := by
  intro n X hX
  obtain ⟨β, hβ, hiso⟩ := exists_adapted_basis X hX
  obtain ⟨γ, hdir, hγ⟩ := exists_dual X β
  have hiso' : ∀ i j, (mirror X γ).omega (γ (Sum.inl i)) (γ (Sum.inl j)) = 0 := by
    have hL := isotropic_span X (Set.range fun i => β (Sum.inl i))
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hiso i j)
    intro i j
    have hm : ∀ i, γ (Sum.inl i) ∈ fibDir β := fun i => by
      rw [← hdir]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact hL _ (hm i) _ (hm j)
  exact ⟨mirror X γ, UnitAddTorus (Fin n), inferInstance, torusCharted n, fib X β hβ, fib (mirror X γ) γ rfl,
    inferInstance, inferInstance, isFibration X β hβ hiso, isFibration (mirror X γ) γ rfl hiso',
    areDual X β γ hβ hdir hγ⟩
