import OMAReductions.R_arxiv_2108_02185_R2

-- Proof of arxiv-2108.02185.R2.H1:
-- Deterministic threshold facts for sparse Gaussian graphical models
-- (Bernstein-Dewar-Gortler-Nixon-Sitharam-Theran, Theorems 1.5, 1.11, 1.19).

namespace OMA.Arxiv210802185H1

open Filter Topology Finset MeasureTheory Set Matrix OMA.S_arxiv_2108_02185
open scoped ContDiff Matrix.Norms.Elementwise

private noncomputable local instance instFintypeSpecified {n : ℕ} (G : Graph n) :
    Fintype (Specified G) :=
  @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) inferInstance

/- ============================================================================
   SECTION 1: Algebraic Independence in ℝ over ℚ and Polynomial Zero Sets
   ============================================================================ -/

private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let f : Polynomial R → List R := fun P => (List.range (P.natDegree + 1)).map P.coeff
  have hfinj : Function.Injective f := by
    intro P Q hPQ
    have hlen : P.natDegree + 1 = Q.natDegree + 1 := by
      have := congrArg List.length hPQ
      simpa [f] using this
    have hdeg : P.natDegree = Q.natDegree := Nat.succ.inj hlen
    ext k
    by_cases hk : k < P.natDegree + 1
    · have hkQ : k < Q.natDegree + 1 := hdeg ▸ hk
      have hget := congrArg (fun l : List R => l[k]?) hPQ
      simp only [f, List.getElem?_map, List.getElem?_range hk, List.getElem?_range hkQ,
        Option.map_some, Option.some.injEq] at hget
      exact hget
    · have hP : P.natDegree < k := by omega
      have hQ : Q.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hP,
        Polynomial.coeff_eq_zero_of_natDegree_lt hQ]
  exact hfinj.countable

private lemma countable_mvPolynomial_rat : ∀ m : ℕ, Countable (MvPolynomial (Fin m) ℚ)
  | 0 => (MvPolynomial.isEmptyRingEquiv ℚ (Fin 0)).symm.surjective.countable
  | m + 1 => by
    have _ : Countable (MvPolynomial (Fin m) ℚ) := countable_mvPolynomial_rat m
    have _ : Countable (Polynomial (MvPolynomial (Fin m) ℚ)) := countable_polynomial
    exact (MvPolynomial.finSuccEquiv ℚ m).symm.surjective.countable

private lemma exists_algebraicIndependent_fin (m : ℕ) :
    ∃ p : Fin m → ℝ, AlgebraicIndependent ℚ p := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih
    let A := Algebra.adjoin ℚ (Set.range x)
    have _ : Countable (MvPolynomial (Fin m) ℚ) := countable_mvPolynomial_rat m
    have _ : Countable A :=
      Function.Surjective.countable hx.aevalEquiv.surjective
    have _ : Countable (Polynomial A) := countable_polynomial
    let bad : Set ℝ :=
      ⋃ (P : {P : Polynomial A // P ≠ 0}), {a : ℝ | Polynomial.aeval a P.1 = 0}
    have hbad_count : bad.Countable := by
      refine Set.countable_iUnion fun P => ?_
      have hPmap : P.1.map (algebraMap A ℝ) ≠ 0 := by
        intro h0
        apply P.2
        ext k
        have hk := congrArg (fun q => Polynomial.coeff q k) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
        simpa using hk
      have hsub : {a : ℝ | Polynomial.aeval a P.1 = 0} ⊆
          ↑(P.1.map (algebraMap A ℝ)).roots.toFinset := by
        intro a ha
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPmap,
          Polynomial.IsRoot.def]
        rw [← Polynomial.eval₂_eq_eval_map]
        exact ha
      exact (Finset.finite_toSet _).countable.mono hsub
    have hex : ∃ a : ℝ, a ∉ bad := by
      by_contra hall
      have huniv : (Set.univ : Set ℝ) ⊆ bad := fun a _ => by
        by_contra hna; exact hall ⟨a, hna⟩
      exact Cardinal.not_countable_real (hbad_count.mono huniv)
    obtain ⟨a, ha⟩ := hex
    let y : Option (Fin m) → ℝ := fun o => o.elim a x
    have hy : AlgebraicIndependent ℚ y := by
      rw [algebraicIndependent_iff_injective_aeval]
      rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
      intro f hf
      have hcomp := hx.aeval_comp_mvPolynomialOptionEquivPolynomialAdjoin a
      have hf' : Polynomial.aeval a (hx.mvPolynomialOptionEquivPolynomialAdjoin f) = 0 := by
        have h1 := RingHom.congr_fun hcomp f
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          AlgHom.coe_toRingHom] at h1
        exact h1.trans hf
      by_contra hf0
      have hP0 : hx.mvPolynomialOptionEquivPolynomialAdjoin f ≠ 0 := by
        intro h0
        exact hf0 (hx.mvPolynomialOptionEquivPolynomialAdjoin.injective (h0.trans (map_zero _).symm))
      exact ha (Set.mem_iUnion.mpr ⟨⟨_, hP0⟩, hf'⟩)
    let e : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv m
    refine ⟨y ∘ e, hy.comp e e.injective⟩

private lemma exists_algebraicIndependent_prod (n d : ℕ) :
    ∃ p : Fin n × Fin d → ℝ, AlgebraicIndependent ℚ p := by
  obtain ⟨q, hq⟩ := exists_algebraicIndependent_fin (n * d)
  let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  exact ⟨q ∘ e, hq.comp e e.injective⟩

private lemma mvPolynomial_aeval_eq_eval {N : ℕ} (x : Fin N → ℝ) (P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.aeval x P = MvPolynomial.eval x P := by
  rfl

private lemma mvPolynomial_zeroSet_volume_zero :
    ∀ (N : ℕ) (P : MvPolynomial (Fin N) ℝ), P ≠ 0 →
      volume {x : Fin N → ℝ | MvPolynomial.aeval x P = 0} = 0
  | 0, P, hP => by
    have hconst : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      ext d
      have hd : d = 0 := Subsingleton.elim _ _
      subst hd
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
      · intro h0
        have hcoeff0 : MvPolynomial.coeff 0 P = 0 := MvPolynomial.notMem_support_iff.mp h0
        simp [hcoeff0]
    have hc0 : MvPolynomial.eval Fin.elim0 P ≠ 0 := by
      intro h0
      apply hP
      rw [hconst, h0, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.aeval x P = 0} = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      change MvPolynomial.aeval x P ≠ 0
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      subst hx
      rw [mvPolynomial_aeval_eq_eval]
      exact hc0
    rw [hempty, measure_empty]
  | N + 1, P, hP => by
    let S : Set (Fin (N + 1) → ℝ) := {x | MvPolynomial.aeval x P = 0}
    have hcont : Continuous (fun x : Fin (N + 1) → ℝ => MvPolynomial.aeval x P) := by
      simp_rw [mvPolynomial_aeval_eq_eval]
      exact MvPolynomial.continuous_eval P
    have hmeas : MeasurableSet S :=
      (isClosed_singleton.preimage hcont).measurableSet
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (0 : Fin (N + 1))
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (0 : Fin (N + 1))
    have hmeas_img : MeasurableSet (e '' S) := e.measurableSet_image.mpr hmeas
    change volume S = 0
    rw [← e.preimage_image S, hmp.measure_preimage hmeas_img.nullMeasurableSet]
    -- Write P as a polynomial in variable 0 with coefficients in MvPolynomial (Fin N) ℝ
    let eqv := (MvPolynomial.finSuccEquiv ℝ N)
    let Q : Polynomial (MvPolynomial (Fin N) ℝ) := eqv P
    have hQ0 : Q ≠ 0 := fun h0 => hP (eqv.injective (h0.trans (map_zero _).symm))
    let leadP : MvPolynomial (Fin N) ℝ := Q.leadingCoeff
    have hlead0 : leadP ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    have hbad_zero : volume {y : Fin N → ℝ | MvPolynomial.aeval y leadP = 0} = 0 :=
      mvPolynomial_zeroSet_volume_zero N leadP hlead0
    -- Use Fubini in the swapped order (integrate over y : Fin N → ℝ first)
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas_img]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas_img) |>.mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr hbad_zero] with y hy
    have hy' : MvPolynomial.aeval y leadP ≠ 0 := hy
    let qy : Polynomial ℝ := Q.map (MvPolynomial.aeval y).toRingHom
    have hqy0 : qy ≠ 0 := by
      intro h0
      apply hy'
      have hdeg := congrArg (fun r => Polynomial.coeff r Q.natDegree) h0
      simpa [qy, leadP, Polynomial.coeff_map] using hdeg
    have hslice_sub : (fun t => (t, y)) ⁻¹' (e '' S) ⊆ (qy.roots.toFinset : Set ℝ) := by
      intro t ht
      simp only [Set.mem_preimage, Set.mem_image] at ht
      obtain ⟨x, hxS, hxe⟩ := ht
      have hx_eq : x = (0 : Fin (N + 1)).insertNth t y :=
        (e.symm_apply_apply x).symm.trans (congrArg e.symm hxe)
      have hxt : x 0 = t := by
        rw [hx_eq, Fin.insertNth_apply_same]
      have hxy : (fun i : Fin N => x i.succ) = y := by
        funext i
        rw [hx_eq, ← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
      have heval : Polynomial.eval t qy = MvPolynomial.aeval x P := by
        have hcons : Fin.cons t y = x := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [hxt]
          · simp [← hxy]
        have hhom : (MvPolynomial.aeval y).toRingHom = MvPolynomial.eval y :=
          RingHom.ext fun f => mvPolynomial_aeval_eq_eval y f
        have h1 := MvPolynomial.eval_eq_eval_mv_eval' y t P
        rw [hcons, ← mvPolynomial_aeval_eq_eval] at h1
        dsimp only [qy, Q, eqv]
        rw [hhom, ← h1]
      have hroot : Polynomial.eval t qy = 0 := heval.trans hxS
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hqy0).mpr hroot))
    exact measure_mono_null hslice_sub ((Finset.finite_toSet _).measure_zero volume)

/- ============================================================================
   SECTION 2: Sard's Theorem for Smooth Maps on Open Subsets of Fin N → ℝ
   ============================================================================ -/

private lemma isOpen_surjective_clm (N M : ℕ) :
    IsOpen {L : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ) | Function.Surjective L} := by
  rw [Metric.isOpen_iff]
  intro L₀ hL₀
  -- Pick a linear right inverse R : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)
  have hri : ∀ j : Fin M, ∃ v : Fin N → ℝ, L₀ v = Pi.single j 1 :=
    fun j => hL₀ (Pi.single j 1)
  choose r hr using hri
  let Rlin : (Fin M → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun y => ∑ j : Fin M, y j • r j
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum] }
  let R : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ) := Rlin.toContinuousLinearMap
  have hLR : L₀.comp R = ContinuousLinearMap.id ℝ (Fin M → ℝ) := by
    ext y k
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, R,
      LinearMap.coe_toContinuousLinearMap', Rlin, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, hr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hcont : Continuous (fun L : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ) => L.comp R) :=
    (ContinuousLinearMap.compL ℝ (Fin M → ℝ) (Fin N → ℝ) (Fin M → ℝ)).flip R |>.continuous
  have hnhds : {T : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) | ∃ e : (Fin M → ℝ) ≃L[ℝ] (Fin M → ℝ),
      (e : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ)) = T} ∈ 𝓝 (L₀.comp R) := by
    rw [hLR]
    exact (ContinuousLinearEquiv.refl ℝ (Fin M → ℝ)).nhds
  have hpre := hcont.continuousAt.preimage_mem_nhds hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨ε, hε, fun L hL => ?_⟩
  obtain ⟨e, he⟩ := hball hL
  intro y
  refine ⟨R (e.symm y), ?_⟩
  have h1 := congrArg (fun T : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) => T (e.symm y)) he
  simpa [ContinuousLinearMap.comp_apply] using h1.symm

private lemma isClosed_critical_in_compact {N M : ℕ} {U K : Set (Fin N → ℝ)}
    (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    {f : (Fin N → ℝ) → (Fin M → ℝ)} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    IsCompact ({x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)} ∩ K) := by
  have hf' : ContinuousOn (fderiv ℝ f) U := by
    have h1 : ContDiffOn ℝ 1 f U := hf.of_le (by simp)
    have h2 := h1.continuousOn_fderivWithin hU.uniqueDiffOn (by simp)
    refine h2.congr fun x hx => ?_
    exact (fderivWithin_of_isOpen hU hx).symm
  have hopen_rel : IsOpen (U ∩ {x | Function.Surjective (fderiv ℝ f x)}) := by
    have := hf'.isOpen_inter_preimage hU (isOpen_surjective_clm N M)
    simpa [Set.preimage] using this
  have hclosed : IsClosed (U ∩ {x | Function.Surjective (fderiv ℝ f x)})ᶜ :=
    hopen_rel.isClosed_compl
  have heq : {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)} ∩ K =
      K ∩ (U ∩ {x | Function.Surjective (fderiv ℝ f x)})ᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_and]
    exact ⟨fun ⟨⟨hxU, hns⟩, hxK⟩ => ⟨hxK, fun _ => hns⟩,
      fun ⟨hxK, h⟩ => ⟨⟨hKU hxK, h (hKU hxK)⟩, hxK⟩⟩
  rw [heq]
  exact hK.inter_right hclosed

private noncomputable def shearEquiv {N : ℕ} (L : (Fin (N + 1) → ℝ) →L[ℝ] ℝ)
    (j₀ : Fin (N + 1)) (hL : L (Pi.single j₀ 1) ≠ 0) :
    (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ) :=
  let c := L (Pi.single j₀ 1)
  let fwd : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    { toFun := fun v => Function.update v j₀ (L v)
      map_add' := fun v w => by
        funext j; by_cases h : j = j₀ <;> simp [Function.update, h, map_add]
      map_smul' := fun t v => by
        funext j; by_cases h : j = j₀ <;> simp [Function.update, h, map_smul] }
  let inv : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    { toFun := fun w => Function.update w j₀ (c⁻¹ * (w j₀ - L (Function.update w j₀ 0)))
      map_add' := fun w₁ w₂ => by
        funext j
        by_cases h : j = j₀
        · subst h
          have hupd : Function.update (w₁ + w₂) j 0 =
              Function.update w₁ j 0 + Function.update w₂ j 0 := by
            funext k; by_cases hk : k = j <;> simp [Function.update, hk]
          simp only [Function.update_self, Pi.add_apply, hupd, map_add]
          ring
        · simp [Function.update, h]
      map_smul' := fun t w => by
        funext j
        by_cases h : j = j₀
        · subst h
          have hupd : Function.update (t • w) j 0 = t • Function.update w j 0 := by
            funext k; by_cases hk : k = j <;> simp [Function.update, hk]
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, hupd, map_smul,
            RingHom.id_apply]
          ring
        · simp [Function.update, h] }
  let linEqv : (Fin (N + 1) → ℝ) ≃ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    LinearEquiv.ofLinearMap fwd inv
      (by
        apply LinearMap.ext; intro w; funext j
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv,
          LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h : j = j₀
        · subst h
          simp only [Function.update_self]
          have hdec : Function.update w j (c⁻¹ * (w j - L (Function.update w j 0))) =
              Function.update w j 0 +
                (c⁻¹ * (w j - L (Function.update w j 0))) • Pi.single j (1 : ℝ) := by
            funext k; by_cases hk : k = j <;> simp [Function.update, hk]
          rw [hdec, map_add, map_smul, smul_eq_mul]
          change L (Function.update w j 0) + c⁻¹ * (w j - L (Function.update w j 0)) * c = w j
          have hc : c ≠ 0 := hL
          field_simp [hc]
          ring
        · simp [Function.update, h])
      (by
        apply LinearMap.ext; intro v; funext j
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv,
          LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h : j = j₀
        · subst h
          simp only [Function.update_self]
          have hupd : Function.update (Function.update v j (L v)) j 0 = Function.update v j 0 := by
            funext k; by_cases hk : k = j <;> simp [Function.update, hk]
          have hdec : v = Function.update v j 0 + v j • Pi.single j (1 : ℝ) := by
            funext k; by_cases hk : k = j <;> simp [Function.update, hk]
          have hLv : L v = L (Function.update v j 0) + v j * c := by
            conv_lhs => rw [hdec]
            rw [map_add, map_smul, smul_eq_mul]
          rw [hupd, hLv]
          have hc : c ≠ 0 := hL
          field_simp [hc]
          ring
        · simp [Function.update, h])
  linEqv.toContinuousLinearEquiv

private lemma shearEquiv_apply {N : ℕ} (L : (Fin (N + 1) → ℝ) →L[ℝ] ℝ)
    (j₀ : Fin (N + 1)) (hL : L (Pi.single j₀ 1) ≠ 0) (v : Fin (N + 1) → ℝ) :
    shearEquiv L j₀ hL v = Function.update v j₀ (L v) := rfl

private lemma hasFDerivAt_update_coord {N : ℕ} {w : (Fin (N + 1) → ℝ) → ℝ}
    {L : (Fin (N + 1) → ℝ) →L[ℝ] ℝ} {x : Fin (N + 1) → ℝ} (j₀ : Fin (N + 1))
    (hw : HasFDerivAt w L x) :
    HasFDerivAt (fun z : Fin (N + 1) → ℝ => Function.update z j₀ (w z))
      (ContinuousLinearMap.pi fun j =>
        if j = j₀ then L else ContinuousLinearMap.proj j) x := by
  rw [hasFDerivAt_pi]
  intro j
  by_cases hj : j = j₀
  · subst hj
    simpa [Function.update_self] using hw
  · have heq : (fun z : Fin (N + 1) → ℝ => Function.update z j₀ (w z) j) =
        fun z => z j := by
      funext z; simp [Function.update, hj]
    rw [heq, if_neg hj]
    exact hasFDerivAt_apply j x

private lemma contDiffOn_update_coord {N : ℕ} {U : Set (Fin (N + 1) → ℝ)}
    {w : (Fin (N + 1) → ℝ) → ℝ} (j₀ : Fin (N + 1))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin (N + 1) → ℝ => Function.update z j₀ (w z)) U := by
  rw [contDiffOn_pi]
  intro j
  by_cases hj : j = j₀
  · subst hj; simpa [Function.update_self] using hw
  · have heq : (fun z : Fin (N + 1) → ℝ => Function.update z j₀ (w z) j) =
        fun z => z j := by
      funext z; simp [Function.update, hj]
    rw [heq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) j).contDiff.contDiffOn

private lemma iteratedDerivWithin_comp_segment {N M : ℕ} {U : Set (Fin N → ℝ)}
    (hU : IsOpen U) {f : (Fin N → ℝ) → (Fin M → ℝ)} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {x v : Fin N → ℝ} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ U) :
    ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k (fun s : ℝ => f (x + s • v)) (Set.Icc (0 : ℝ) 1) t =
        iteratedFDeriv ℝ k f (x + t • v) (fun _ => v)
  | 0, t, _ => by
    simp [iteratedDerivWithin_zero, iteratedFDeriv_zero_apply]
  | k + 1, t, ht => by
    rw [iteratedDerivWithin_succ]
    have hcongr : Set.EqOn
        (iteratedDerivWithin k (fun s : ℝ => f (x + s • v)) (Set.Icc (0 : ℝ) 1))
        (fun s : ℝ => iteratedFDeriv ℝ k f (x + s • v) (fun _ => v))
        (Set.Icc (0 : ℝ) 1) :=
      fun s hs => iteratedDerivWithin_comp_segment hU hf hseg k s hs
    rw [derivWithin_congr hcongr (hcongr ht)]
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x + t • v) := by
      have hcd_inf : ContDiffAt ℝ (⊤ : ℕ∞) f (x + t • v) :=
        (hf (x + t • v) (hseg t ht)).contDiffAt (hU.mem_nhds (hseg t ht))
      have hle : (1 : WithTop ℕ∞) + (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast (le_top : ((1 + k : ℕ) : ℕ∞) ≤ ⊤)
      exact (hcd_inf.iteratedFDeriv_right hle).differentiableAt (by simp)
    have hseg_deriv : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin N → ℝ) (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin N → ℝ) (Fin M → ℝ) (fun _ => v)
    have hcomp : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k f (x + s • v) (fun _ => v))
        (ev ((fderiv ℝ (iteratedFDeriv ℝ k f) (x + t • v)) v)) t := by
      have h1 := hdiff_it.hasFDerivAt.comp_hasDerivAt t hseg_deriv
      exact ev.hasFDerivAt.comp_hasDerivAt t h1
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
      uniqueDiffOn_Icc (zero_lt_one) t ht
    rw [hcomp.hasDerivWithinAt.derivWithin huniq]
    change (fderiv ℝ (iteratedFDeriv ℝ k f) (x + t • v)) v (fun _ => v) =
      iteratedFDeriv ℝ (k + 1) f (x + t • v) (fun _ => v)
    rw [iteratedFDeriv_succ_apply_left]
    rfl

private lemma volume_closedBall_pi {M : ℕ} (y : Fin M → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall y R) = ENNReal.ofReal (2 * R) ^ M := by
  have hpi : Metric.closedBall y R = Set.univ.pi fun i => Metric.closedBall (y i) R := by
    ext z
    simp [Metric.mem_closedBall, dist_pi_le_iff hR]
  rw [hpi, MeasureTheory.volume_pi_pi]
  simp [Real.volume_closedBall]

private lemma sard_critical_measure_zero :
    ∀ (N M : ℕ), 1 ≤ M →
    ∀ (U : Set (Fin N → ℝ)), IsOpen U →
    ∀ (f : (Fin N → ℝ) → (Fin M → ℝ)), ContDiffOn ℝ (⊤ : ℕ∞) f U →
    volume (f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}) = 0
  | 0, M, hM, U, _, f, _ => by
    have hsub : f '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)} ⊆ {f Fin.elim0} := by
      rintro _ ⟨x, _, rfl⟩
      simp [Subsingleton.elim x Fin.elim0]
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    exact measure_mono_null hsub (measure_singleton _)
  | N + 1, M, hM, U, hU, f, hf => by
    let C : Set (Fin (N + 1) → ℝ) := {x ∈ U | ¬ Function.Surjective (fderiv ℝ f x)}
    let Ck : ℕ → Set (Fin (N + 1) → ℝ) := fun k =>
      {x ∈ C | ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0}
    -- Part A: Ck (N + 1) has image of measure 0 via Taylor's theorem on rational cubes
    have hPartA : volume (f '' Ck (N + 1)) = 0 := by
      let cubes : Set ((Fin (N + 1) → ℚ) × ℚ) :=
        {p | 0 < p.2 ∧ Metric.closedBall (fun i => (p.1 i : ℝ)) (p.2 : ℝ) ⊆ U}
      have hcov : Ck (N + 1) ⊆ ⋃ p ∈ cubes,
          Ck (N + 1) ∩ Metric.closedBall (fun i => (p.1 i : ℝ)) (p.2 : ℝ) := by
        intro x hx
        have hxU : x ∈ U := hx.1.1
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
        obtain ⟨q, hq0, hqlt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 3 by linarith)
        have hrat : ∀ i : Fin (N + 1), ∃ r : ℚ, |(r : ℝ) - x i| < (q : ℝ) := fun i => by
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x i - (q : ℝ) < x i + (q : ℝ) by linarith)
          exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        choose c hc using hrat
        have hcube_sub : Metric.closedBall (fun i => (c i : ℝ)) (q : ℝ) ⊆ U := by
          intro z hz
          apply hball
          rw [Metric.mem_ball, dist_pi_lt_iff hε]
          intro i
          rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)] at hz
          have h1 : |z i - (c i : ℝ)| ≤ (q : ℝ) := by simpa [Real.dist_eq] using hz i
          have h2 : |(c i : ℝ) - x i| < (q : ℝ) := hc i
          have h3 : |z i - x i| ≤ |z i - (c i : ℝ)| + |(c i : ℝ) - x i| := by
            simpa [sub_add_sub_cancel] using abs_add_le (z i - (c i : ℝ)) ((c i : ℝ) - x i)
          rw [Real.dist_eq]
          linarith
        have hx_in : x ∈ Metric.closedBall (fun i => (c i : ℝ)) (q : ℝ) := by
          rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)]
          intro i
          rw [Real.dist_eq, abs_sub_comm]
          exact le_of_lt (hc i)
        refine Set.mem_biUnion (show (c, q) ∈ cubes from ⟨by exact_mod_cast hq0, hcube_sub⟩)
          ⟨hx, hx_in⟩
      have hcube_zero : ∀ p ∈ cubes,
          volume (f '' (Ck (N + 1) ∩ Metric.closedBall (fun i => (p.1 i : ℝ)) (p.2 : ℝ))) = 0 := by
        rintro ⟨c, q⟩ ⟨hqpos, hQsub⟩
        let a : ℝ := (q : ℝ)
        have ha : 0 < a := Rat.cast_pos.mpr hqpos
        let Q : Set (Fin (N + 1) → ℝ) := Metric.closedBall (fun i => (c i : ℝ)) a
        have hQcomp : IsCompact Q := isCompact_closedBall _ _
        have hcont_it : ContinuousOn (fun z => ‖iteratedFDeriv ℝ (N + 2) f z‖) Q := by
          have hcd : ContDiffOn ℝ ((N + 2 : ℕ) : WithTop ℕ∞) f U :=
            hf.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
          have hc1 := hcd.continuousOn_iteratedFDerivWithin (m := N + 2) le_rfl hU.uniqueDiffOn
          refine (hc1.norm.mono hQsub).congr fun z hz => ?_
          dsimp only
          rw [← iteratedFDerivWithin_of_isOpen (N + 2) hU (hQsub hz)]
        obtain ⟨K₀, hK₀⟩ := hQcomp.exists_bound_of_continuousOn hcont_it
        let K : ℝ := max K₀ 1
        have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hKbd : ∀ z ∈ Q, ‖iteratedFDeriv ℝ (N + 2) f z‖ ≤ K := fun z hz => by
          have h1 := hK₀ z hz
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
          exact h1.trans (le_max_left _ _)
        -- Taylor bound on Q
        have htaylor : ∀ x ∈ Ck (N + 1) ∩ Q, ∀ y ∈ Q,
            ‖f y - f x‖ ≤ K * ‖y - x‖ ^ (N + 2) := by
          rintro x ⟨hxC, hxQ⟩ y hyQ
          have hQconv : Convex ℝ Q := convex_closedBall _ _
          have hsegQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ Q := fun t ht => by
            have : x + t • (y - x) = (1 - t) • x + t • y := by
              ext i; simp; ring
            rw [this]
            exact hQconv hxQ hyQ (by linarith [ht.2]) ht.1 (by ring)
          have hsegU : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ U := fun t ht => hQsub (hsegQ t ht)
          let γ : ℝ → (Fin M → ℝ) := fun t => f (x + t • (y - x))
          have hγ_cd : ContDiffOn ℝ ((N + 1 : ℕ) + 1) γ (Set.Icc (0 : ℝ) 1) := by
            have hle : (((N + 1 : ℕ) : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
              exact_mod_cast (le_top : ((N + 2 : ℕ) : ℕ∞) ≤ ⊤)
            have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => x + t • (y - x)) :=
              contDiff_const.add (contDiff_id.smul contDiff_const)
            exact (hf.of_le hle).comp (hlin.of_le hle).contDiffOn fun t ht => hsegU t ht
          have hbd_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ‖iteratedDerivWithin (N + 2) γ (Set.Icc (0 : ℝ) 1) t‖ ≤ K * ‖y - x‖ ^ (N + 2) := by
            intro t ht
            rw [iteratedDerivWithin_comp_segment hU hf hsegU (N + 2) t ht]
            calc ‖iteratedFDeriv ℝ (N + 2) f (x + t • (y - x)) (fun _ => y - x)‖
                ≤ ‖iteratedFDeriv ℝ (N + 2) f (x + t • (y - x))‖ *
                    ∏ _i : Fin (N + 2), ‖y - x‖ :=
                  ContinuousMultilinearMap.le_opNorm _ _
              _ = ‖iteratedFDeriv ℝ (N + 2) f (x + t • (y - x))‖ * ‖y - x‖ ^ (N + 2) := by
                  simp
              _ ≤ K * ‖y - x‖ ^ (N + 2) :=
                  mul_le_mul_of_nonneg_right (hKbd _ (hsegQ t ht)) (by positivity)
          have hrem := taylor_mean_remainder_bound (n := N + 1) (zero_le_one : (0 : ℝ) ≤ 1)
            hγ_cd (Set.right_mem_Icc.mpr zero_le_one) hbd_γ
          have htpoly : taylorWithinEval γ (N + 1) (Set.Icc (0 : ℝ) 1) 0 1 = f x := by
            rw [taylor_within_apply]
            rw [Finset.sum_eq_single 0]
            · simp [γ]
            · intro j hj hj0
              have hjle : j ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
              rw [iteratedDerivWithin_comp_segment hU hf hsegU j 0
                (Set.left_mem_Icc.mpr zero_le_one)]
              simp [hxC.2 j hj1 hjle]
            · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos _))).elim
          rw [htpoly] at hrem
          have hγ1 : γ 1 = f y := by simp [γ]
          rw [hγ1, sub_zero, one_pow, mul_one] at hrem
          have hfac : (1 : ℝ) ≤ ((N + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (N + 1)
          exact hrem.trans (div_le_self (by positivity) hfac)
        -- Subdivide Q into r^(N+1) subcubes of radius a / r
        have hbound_r : ∀ r : ℕ, 0 < r →
            volume (f '' (Ck (N + 1) ∩ Q)) ≤
              ENNReal.ofReal ((2 * K * (2 * a) ^ (N + 2)) ^ M / (r : ℝ)) := by
          intro r hr
          have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
          let subCenter : (Fin (N + 1) → Fin r) → (Fin (N + 1) → ℝ) := fun σ i =>
            (c i : ℝ) - a + (2 * (σ i).1 + 1) * (a / r)
          have hsubcov : Q ⊆ ⋃ σ : Fin (N + 1) → Fin r, Metric.closedBall (subCenter σ) (a / r) := by
            intro z hz
            rw [Metric.mem_closedBall, dist_pi_le_iff ha.le] at hz
            have hidx : ∀ i : Fin (N + 1), ∃ k : Fin r,
                |z i - ((c i : ℝ) - a + (2 * k.1 + 1) * (a / r))| ≤ a / r := by
              intro i
              have hzi : |(z i) - (c i : ℝ)| ≤ a := by simpa [Real.dist_eq] using hz i
              have hlo : (c i : ℝ) - a ≤ z i := by linarith [(abs_le.mp hzi).1]
              have hhi : z i ≤ (c i : ℝ) + a := by linarith [(abs_le.mp hzi).2]
              let t : ℝ := (z i - ((c i : ℝ) - a)) / (2 * a / r)
              have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
              have htr : t ≤ r := by
                dsimp [t]
                rw [div_le_iff₀ (by positivity)]
                have : (r : ℝ) * (2 * a / r) = 2 * a := by field_simp [hrR.ne']
                linarith
              let k0 : ℕ := min (r - 1) ⌊t⌋₊
              have hk0lt : k0 < r := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hr zero_lt_one)
              refine ⟨⟨k0, hk0lt⟩, ?_⟩
              have hk_le : (k0 : ℝ) ≤ t := by
                by_cases hfl : ⌊t⌋₊ ≤ r - 1
                · have : k0 = ⌊t⌋₊ := Nat.min_eq_right hfl
                  rw [this]; exact Nat.floor_le ht0
                · have : k0 = r - 1 := Nat.min_eq_left (by omega)
                  have hge : (r - 1 : ℕ) ≤ ⌊t⌋₊ := by omega
                  rw [this]
                  exact (Nat.cast_le.mpr hge).trans (Nat.floor_le ht0)
              have ht_le : t ≤ (k0 : ℝ) + 1 := by
                by_cases hfl : ⌊t⌋₊ ≤ r - 1
                · have : k0 = ⌊t⌋₊ := Nat.min_eq_right hfl
                  rw [this]; exact le_of_lt (Nat.lt_floor_add_one t)
                · have : k0 = r - 1 := Nat.min_eq_left (by omega)
                  rw [this, Nat.cast_sub (Nat.succ_le_of_lt hr), Nat.cast_one]
                  linarith
              have hstep : z i - ((c i : ℝ) - a) = 2 * t * (a / r) := by
                have h0 : z i - ((c i : ℝ) - a) = t * (2 * a / r) := by
                  dsimp [t]; field_simp [ha.ne', hrR.ne']
                rw [h0]; ring
              rw [abs_le]
              dsimp only
              constructor <;> nlinarith [div_pos ha hrR, hstep, hk_le, ht_le]
            choose σ hσ using hidx
            refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
            rw [Metric.mem_closedBall, dist_pi_le_iff (div_nonneg ha.le hrR.le)]
            intro i; simpa [Real.dist_eq, subCenter] using hσ i
          have himg_cov : f '' (Ck (N + 1) ∩ Q) ⊆
              ⋃ σ : Fin (N + 1) → Fin r,
                f '' (Ck (N + 1) ∩ Q ∩ Metric.closedBall (subCenter σ) (a / r)) := by
            rintro _ ⟨z, ⟨hzC, hzQ⟩, rfl⟩
            obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp (hsubcov hzQ)
            exact Set.mem_iUnion.mpr ⟨σ, z, ⟨⟨hzC, hzQ⟩, hσ⟩, rfl⟩
          have heach : ∀ σ : Fin (N + 1) → Fin r,
              volume (f '' (Ck (N + 1) ∩ Q ∩ Metric.closedBall (subCenter σ) (a / r))) ≤
                ENNReal.ofReal ((2 * K * (2 * a / r) ^ (N + 2)) ^ M) := by
            intro σ
            by_cases hem : (Ck (N + 1) ∩ Q ∩ Metric.closedBall (subCenter σ) (a / r)).Nonempty
            · obtain ⟨x₀, ⟨hx₀C, hx₀Q⟩, hx₀B⟩ := hem
              have hsubB : f '' (Ck (N + 1) ∩ Q ∩ Metric.closedBall (subCenter σ) (a / r)) ⊆
                  Metric.closedBall (f x₀) (K * (2 * a / r) ^ (N + 2)) := by
                rintro _ ⟨y, ⟨⟨_, hyQ⟩, hyB⟩, rfl⟩
                rw [Metric.mem_closedBall, dist_eq_norm]
                have hdist : ‖y - x₀‖ ≤ 2 * a / r := by
                  have h1 : dist y (subCenter σ) ≤ a / r := Metric.mem_closedBall.mp hyB
                  have h2 : dist x₀ (subCenter σ) ≤ a / r := Metric.mem_closedBall.mp hx₀B
                  calc ‖y - x₀‖ = dist y x₀ := (dist_eq_norm y x₀).symm
                    _ ≤ dist y (subCenter σ) + dist (subCenter σ) x₀ := dist_triangle _ _ _
                    _ = dist y (subCenter σ) + dist x₀ (subCenter σ) := by
                        rw [dist_comm (subCenter σ) x₀]
                    _ ≤ a / r + a / r := add_le_add h1 h2
                    _ = 2 * a / r := by ring
                exact (htaylor x₀ ⟨hx₀C, hx₀Q⟩ y hyQ).trans
                  (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hdist _) hKpos.le)
              calc volume (f '' _)
                  ≤ volume (Metric.closedBall (f x₀) (K * (2 * a / r) ^ (N + 2))) :=
                    measure_mono hsubB
                _ = ENNReal.ofReal (2 * (K * (2 * a / r) ^ (N + 2))) ^ M :=
                    volume_closedBall_pi (f x₀) (by positivity)
                _ = ENNReal.ofReal ((2 * K * (2 * a / r) ^ (N + 2)) ^ M) := by
                    rw [← ENNReal.ofReal_pow (by positivity)]; ring_nf
            · rw [Set.not_nonempty_iff_eq_empty.mp hem, Set.image_empty, measure_empty]
              exact bot_le
          calc volume (f '' (Ck (N + 1) ∩ Q))
              ≤ ∑ σ : Fin (N + 1) → Fin r,
                  volume (f '' (Ck (N + 1) ∩ Q ∩ Metric.closedBall (subCenter σ) (a / r))) :=
                (measure_mono himg_cov).trans (measure_iUnion_fintype_le _ _)
            _ ≤ ∑ _σ : Fin (N + 1) → Fin r,
                  ENNReal.ofReal ((2 * K * (2 * a / r) ^ (N + 2)) ^ M) :=
                Finset.sum_le_sum fun σ _ => heach σ
            _ = ENNReal.ofReal ((r : ℝ) ^ (N + 1) * (2 * K * (2 * a / r) ^ (N + 2)) ^ M) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  Fintype.card_fin, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  Nat.cast_pow]
            _ ≤ ENNReal.ofReal ((2 * K * (2 * a) ^ (N + 2)) ^ M / (r : ℝ)) := by
                apply ENNReal.ofReal_le_ofReal
                have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
                have hexp : (r : ℝ) ^ (N + 1) * (2 * K * (2 * a / r) ^ (N + 2)) ^ M =
                    (2 * K * (2 * a) ^ (N + 2)) ^ M / (r : ℝ) ^ ((N + 2) * M - (N + 1)) := by
                  have hge : N + 1 ≤ (N + 2) * M := by nlinarith
                  have hpow : (2 * K * (2 * a / r) ^ (N + 2)) ^ M =
                      (2 * K * (2 * a) ^ (N + 2)) ^ M / (r : ℝ) ^ ((N + 2) * M) := by
                    rw [div_pow, ← mul_div_assoc, div_pow, ← pow_mul]
                  rw [hpow, mul_div_assoc']
                  rw [eq_div_iff (pow_ne_zero _ hrR.ne'), div_mul_eq_mul_div,
                    div_eq_iff (pow_ne_zero _ hrR.ne')]
                  have h1 : (r : ℝ) ^ (N + 1) * (r : ℝ) ^ ((N + 2) * M - (N + 1)) =
                      (r : ℝ) ^ ((N + 2) * M) := by
                    rw [← pow_add, Nat.add_sub_cancel' hge]
                  linear_combination (2 * K * (2 * a) ^ (N + 2)) ^ M * h1
                rw [hexp]
                have hpow_ge : (r : ℝ) ≤ (r : ℝ) ^ ((N + 2) * M - (N + 1)) := by
                  have h1 : 1 ≤ (N + 2) * M - (N + 1) := by
                    have hmul : N + 2 ≤ (N + 2) * M := Nat.le_mul_of_pos_right _ hM
                    omega
                  simpa using pow_le_pow_right₀ hr1 h1
                exact div_le_div_of_nonneg_left (by positivity) hrR hpow_ge
        refine le_antisymm ?_ bot_le
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        rw [zero_add]
        have hεR : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
        let Cconst : ℝ := (2 * K * (2 * a) ^ (N + 2)) ^ M
        obtain ⟨r, hr⟩ := exists_nat_gt (max 1 (Cconst / (ε : ℝ)))
        have hrpos : 0 < r := by
          have : (1 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr
          exact_mod_cast (lt_trans zero_lt_one this)
        have hdiv : Cconst / (r : ℝ) ≤ (ε : ℝ) := by
          have hrgt : Cconst / (ε : ℝ) < r := lt_of_le_of_lt (le_max_right _ _) hr
          rw [div_le_iff₀ (Nat.cast_pos.mpr hrpos)]
          have h1 := (div_lt_iff₀ hεR).mp hrgt
          linarith
        calc volume (f '' (Ck (N + 1) ∩ Q))
            ≤ ENNReal.ofReal (Cconst / (r : ℝ)) := hbound_r r hrpos
          _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hdiv
          _ = (ε : ENNReal) := ENNReal.ofReal_coe_nnreal
      have himg : f '' Ck (N + 1) ⊆
          ⋃ p ∈ cubes, f '' (Ck (N + 1) ∩ Metric.closedBall (fun i => (p.1 i : ℝ)) (p.2 : ℝ)) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hcov hx)
        exact Set.mem_biUnion hp ⟨x, hxp, rfl⟩
      exact measure_mono_null himg ((measure_biUnion_null_iff (Set.to_countable cubes)).mpr hcube_zero)
    -- Part B: Ck k \ Ck (k + 1) has image of measure 0 for 1 <= k <= N
    have hPartB : ∀ k, 1 ≤ k → k ≤ N → volume (f '' (Ck k \ Ck (k + 1))) = 0 := by
      intro k hk1 _
      have hloc : ∀ x ∈ Ck k \ Ck (k + 1),
          ∃ V : Set (Fin (N + 1) → ℝ), IsOpen V ∧ x ∈ V ∧ volume (f '' (Ck k ∩ V)) = 0 := by
        intro x ⟨hxCk, hxn⟩
        have hxU : x ∈ U := hxCk.1.1
        have hne : iteratedFDeriv ℝ (k + 1) f x ≠ 0 := by
          intro h0
          apply hxn
          refine ⟨hxCk.1, fun j hj1 hjle => ?_⟩
          rcases Nat.eq_or_lt_of_le hjle with rfl | hlt
          · exact h0
          · exact hxCk.2 j hj1 (Nat.lt_succ_iff.mp hlt)
        -- Find a non-vanishing partial derivative of order k + 1
        have hpart_ne : ∃ (i₀ : Fin M) (v : Fin (k + 1) → Fin (N + 1)),
            iteratedFDeriv ℝ (k + 1) f x (fun r => Pi.single (v r) (1 : ℝ)) i₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          ext m i₀
          -- Multilinear map vanishing on standard basis tuples is zero
          have hbasis : ∀ (t : ℕ) (L : ContinuousMultilinearMap ℝ
              (fun _ : Fin t => Fin (N + 1) → ℝ) ℝ),
              (∀ v : Fin t → Fin (N + 1), L (fun r => Pi.single (v r) 1) = 0) →
              ∀ u : Fin t → Fin (N + 1) → ℝ, L u = 0 := by
            intro t
            induction t with
            | zero =>
              intro L hL u
              have hu : u = fun r => Pi.single (Fin.elim0 r) 1 := funext fun r => Fin.elim0 r
              rw [hu]; exact hL Fin.elim0
            | succ t ih =>
              intro L hL u
              have hu0 : u 0 = ∑ j : Fin (N + 1), (u 0 j) • Pi.single j (1 : ℝ) := by
                funext l; simp [Finset.sum_apply, Pi.single_apply]
              have hu_eq : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
              rw [hu_eq, hu0]
              have hlin : ∀ (s : Finset (Fin (N + 1))) (a : Fin (N + 1) → ℝ),
                  L (Fin.cons (∑ j ∈ s, a j • Pi.single j (1 : ℝ)) (Fin.tail u)) =
                    ∑ j ∈ s, a j * L (Fin.cons (Pi.single j 1) (Fin.tail u)) := by
                intro s a
                induction s using Finset.induction with
                | empty =>
                  simp only [Finset.sum_empty]
                  exact L.map_coord_zero 0 (by simp)
                | insert j s hj ihs =>
                  rw [Finset.sum_insert hj, Finset.sum_insert hj]
                  have hupd : Fin.cons (a j • Pi.single j (1 : ℝ) + ∑ l ∈ s, a l • Pi.single l 1)
                      (Fin.tail u) =
                    Function.update (Fin.cons 0 (Fin.tail u)) 0
                      (a j • Pi.single j 1 + ∑ l ∈ s, a l • Pi.single l 1) := by
                    funext r; refine Fin.cases (by simp) (fun _ => by simp) r
                  rw [hupd, L.map_update_add, L.map_update_smul, smul_eq_mul]
                  have h1 : Function.update (Fin.cons 0 (Fin.tail u)) 0 (Pi.single j 1) =
                      Fin.cons (Pi.single j 1) (Fin.tail u) := by
                    funext r; refine Fin.cases (by simp) (fun _ => by simp) r
                  have h2 : Function.update (Fin.cons 0 (Fin.tail u)) 0
                      (∑ l ∈ s, a l • Pi.single l 1) =
                      Fin.cons (∑ l ∈ s, a l • Pi.single l 1) (Fin.tail u) := by
                    funext r; refine Fin.cases (by simp) (fun _ => by simp) r
                  rw [h1, h2, ihs]
              rw [hlin]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hzero : L (Fin.cons (Pi.single j 1) (Fin.tail u)) = 0 := by
                let L' : ContinuousMultilinearMap ℝ (fun _ : Fin t => Fin (N + 1) → ℝ) ℝ :=
                  L.curryLeft (Pi.single j 1)
                have hL' : ∀ v' : Fin t → Fin (N + 1), L' (fun r => Pi.single (v' r) 1) = 0 := by
                  intro v'
                  change L (Fin.cons (Pi.single j 1) (fun r => Pi.single (v' r) 1)) = 0
                  have hcons : Fin.cons (α := fun _ : Fin (t + 1) => Fin (N + 1) → ℝ)
                        (Pi.single (M := fun _ => ℝ) j (1 : ℝ))
                        (fun r => Pi.single (M := fun _ => ℝ) (v' r) (1 : ℝ)) =
                      fun r => Pi.single (M := fun _ => ℝ)
                        (Fin.cons (α := fun _ => Fin (N + 1)) j v' r) (1 : ℝ) := by
                    funext r; refine Fin.cases (by simp) (fun _ => by simp) r
                  rw [hcons]; exact hL (Fin.cons (α := fun _ => Fin (N + 1)) j v')
                exact ih L' hL' (Fin.tail u)
              rw [hzero, mul_zero]
          let L : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Fin (N + 1) → ℝ) ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) i₀).compContinuousMultilinearMap
              (iteratedFDeriv ℝ (k + 1) f x)
          exact hbasis (k + 1) L (fun v => hall i₀ v) m
        obtain ⟨i₀, v, hv⟩ := hpart_ne
        let j₀ : Fin (N + 1) := v 0
        let w : (Fin (N + 1) → ℝ) → ℝ := fun z =>
          iteratedFDeriv ℝ k f z (fun r : Fin k => Pi.single (v r.succ) (1 : ℝ)) i₀
        have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w U := by
          have hit : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k f) U := fun z hz => by
            have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
              exact_mod_cast (le_top : (⊤ : ℕ∞) + (k : ℕ∞) ≤ ⊤)
            exact (((hf z hz).contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right hle).contDiffWithinAt
          let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin (N + 1) → ℝ) (Fin M → ℝ) →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) i₀).comp
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin (N + 1) → ℝ) (Fin M → ℝ)
                (fun r : Fin k => Pi.single (v r.succ) (1 : ℝ)))
          exact ev.contDiff.contDiffOn.comp hit (Set.mapsTo_univ _ _)
        have hw_zero : ∀ z ∈ Ck k, w z = 0 := fun z hz => by
          simp [w, hz.2 k hk1 le_rfl]
        have hw_deriv : fderiv ℝ w x (Pi.single j₀ 1) ≠ 0 := by
          have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x := by
            have hle : (1 : WithTop ℕ∞) + (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
              exact_mod_cast (le_top : ((1 + k : ℕ) : ℕ∞) ≤ ⊤)
            exact (((hf x hxU).contDiffAt (hU.mem_nhds hxU)).iteratedFDeriv_right
              hle).differentiableAt (by simp)
          have h1 := hdiff_it.iteratedFDeriv_succ_apply_left' (m := fun r => Pi.single (v r) (1 : ℝ))
          have htail : Fin.tail (fun r : Fin (k + 1) => Pi.single (M := fun _ => ℝ) (v r) (1 : ℝ)) =
              fun r : Fin k => Pi.single (M := fun _ => ℝ) (v r.succ) (1 : ℝ) := by
            funext r; rfl
          rw [htail] at h1
          have h2 : fderiv ℝ w x (Pi.single j₀ 1) =
              iteratedFDeriv ℝ (k + 1) f x (fun r => Pi.single (v r) (1 : ℝ)) i₀ := by
            have hdiff_y : DifferentiableAt ℝ
                (fun y => iteratedFDeriv ℝ k f y (fun r : Fin k => Pi.single (v r.succ) (1 : ℝ))) x :=
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin (N + 1) → ℝ) (Fin M → ℝ)
                (fun r : Fin k => Pi.single (v r.succ) (1 : ℝ))).differentiableAt.comp x hdiff_it
            have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) i₀).hasFDerivAt.comp
              x hdiff_y.hasFDerivAt
            have heq := congrArg (fun L => L (Pi.single j₀ 1)) hproj.fderiv
            simpa [w, j₀, h1, Function.comp_def] using heq
          rw [h2]; exact hv
        let h : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) := fun z => Function.update z j₀ (w z)
        have hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) h U := contDiffOn_update_coord j₀ hw_cd
        let Lh : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ) :=
          shearEquiv (fderiv ℝ w x) j₀ hw_deriv
        have hh_fderiv : HasFDerivAt h (Lh : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) x := by
          have hw_f : HasFDerivAt w (fderiv ℝ w x) x :=
            ((hw_cd x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp) |>.hasFDerivAt
          have h1 := hasFDerivAt_update_coord j₀ hw_f
          have heq : (Lh : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) =
              ContinuousLinearMap.pi fun j =>
                if j = j₀ then fderiv ℝ w x else ContinuousLinearMap.proj j := by
            apply ContinuousLinearMap.ext; intro u; funext j
            change shearEquiv (fderiv ℝ w x) j₀ hw_deriv u j = _
            rw [shearEquiv_apply]
            by_cases hj : j = j₀
            · subst hj; simp
            · simp [Function.update, hj]
          rw [heq]
          exact h1
        let e := ((hh_cd x hxU).contDiffAt (hU.mem_nhds hxU)).toOpenPartialHomeomorph h hh_fderiv
          (by simp)
        -- Shrink e.target to open V' where e.symm lands in U and dh is invertible
        have hcont_dh : ContinuousOn (fderiv ℝ h) U := by
          have h1 : ContDiffOn ℝ 1 h U :=
            hh_cd.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
          exact (h1.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
            fun z hz => (fderivWithin_of_isOpen hU hz).symm
        let invSet : Set (Fin (N + 1) → ℝ) :=
          {z ∈ U | ∃ eqv : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ), (eqv : _ →L[ℝ] _) = fderiv ℝ h z}
        have hinv_open : IsOpen invSet := by
          have hopen_eqv : IsOpen {T : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) |
              ∃ eqv : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ), (eqv : _ →L[ℝ] _) = T} := by
            rw [isOpen_iff_mem_nhds]
            rintro T ⟨eqv, rfl⟩
            exact eqv.nhds
          exact hcont_dh.isOpen_inter_preimage hU hopen_eqv
        have hx_inv : x ∈ invSet := ⟨hxU, Lh, hh_fderiv.fderiv.symm⟩
        let V : Set (Fin (N + 1) → ℝ) := e.source ∩ invSet
        have hV_open : IsOpen V := e.open_source.inter hinv_open
        have hx_V : x ∈ V := ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hx_inv⟩
        let V' : Set (Fin (N + 1) → ℝ) := e.target ∩ e.symm ⁻¹' V
        have hV'_open : IsOpen V' := e.isOpen_inter_preimage_symm hV_open
        have he_symm_cd : ContDiffOn ℝ (⊤ : ℕ∞) e.symm V' := by
          intro y hy
          have hy_t : y ∈ e.target := hy.1
          have hy_inv : e.symm y ∈ invSet := hy.2.2
          obtain ⟨eqv, heqv⟩ := hy_inv.2
          have hf_at : HasFDerivAt e (eqv : _ →L[ℝ] _) (e.symm y) := by
            have hdiff := ((hh_cd (e.symm y) hy_inv.1).contDiffAt
              (hU.mem_nhds hy_inv.1)).differentiableAt (by simp) |>.hasFDerivAt
            rw [← heqv] at hdiff
            exact hdiff
          exact (e.contDiffAt_symm hy_t hf_at
            ((hh_cd (e.symm y) hy_inv.1).contDiffAt (hU.mem_nhds hy_inv.1))).contDiffWithinAt
        let ι : (Fin N → ℝ) → (Fin (N + 1) → ℝ) := Fin.insertNth (α := fun _ => ℝ) j₀ 0
        have hι_cd : ContDiff ℝ (⊤ : ℕ∞) ι := by
          rw [contDiff_pi]
          intro j
          by_cases hj : j = j₀
          · subst hj; simpa [ι] using contDiff_const
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
            simpa [ι, Fin.insertNth_apply_succAbove] using contDiff_apply ℝ ℝ r
        let W : Set (Fin N → ℝ) := ι ⁻¹' V'
        have hW_open : IsOpen W := hV'_open.preimage hι_cd.continuous
        let g : (Fin N → ℝ) → (Fin M → ℝ) := fun u => f (e.symm (ι u))
        have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g W :=
          (hf.comp he_symm_cd (fun y hy => hy.2.2.1)).comp hι_cd.contDiffOn (fun _ hu => hu)
        have hsub_g : f '' (Ck k ∩ V) ⊆
            g '' {u ∈ W | ¬ Function.Surjective (fderiv ℝ g u)} := by
          rintro _ ⟨z, ⟨hzC, hzV⟩, rfl⟩
          have hz_src : z ∈ e.source := hzV.1
          have hz_tgt : h z ∈ e.target := e.map_source hz_src
          have hhz_j0 : h z j₀ = 0 := by simp [h, hw_zero z hzC]
          let u : Fin N → ℝ := j₀.removeNth (h z)
          have hιu : ι u = h z := by
            funext j
            by_cases hj : j = j₀
            · subst hj; simp [ι, hhz_j0]
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
              simp [ι, u, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
          have hes_hz : e.symm (h z) = z := e.left_inv hz_src
          have huW : u ∈ W := by
            refine ⟨hιu ▸ hz_tgt, ?_⟩
            change e.symm (ι u) ∈ V
            rw [hιu, hes_hz]
            exact hzV
          have hgu : g u = f z := by
            simp only [g, hιu]
            exact congrArg f hes_hz
          have hns_g : ¬ Function.Surjective (fderiv ℝ g u) := by
            have hfz0 : fderiv ℝ f z = 0 := by
              have h1 := hzC.2 1 le_rfl hk1
              apply ContinuousLinearMap.ext
              intro w
              have := congrArg (fun M => M (fun _ => w)) h1
              simpa [iteratedFDeriv_one_apply] using this
            have hdiff_s : DifferentiableAt ℝ (fun y => e.symm (ι y)) u :=
              ((he_symm_cd (ι u) huW).contDiffAt (hV'_open.mem_nhds huW)).differentiableAt
                (by simp) |>.comp u (hι_cd.differentiable (by simp) u)
            have hdiff_f : DifferentiableAt ℝ f (e.symm (ι u)) :=
              ((hf (e.symm (ι u)) huW.2.2.1).contDiffAt
                (hU.mem_nhds huW.2.2.1)).differentiableAt (by simp)
            have hchain : fderiv ℝ g u =
                (fderiv ℝ f (e.symm (ι u))).comp (fderiv ℝ (fun y => e.symm (ι y)) u) :=
              fderiv_comp u hdiff_f hdiff_s
            have hsymm_z : e.symm (ι u) = z := by rw [hιu]; exact e.left_inv hz_src
            rw [hchain, hsymm_z, hfz0, ContinuousLinearMap.zero_comp]
            intro hsurj
            obtain ⟨w, hw⟩ := hsurj (fun _ => 1)
            have h01 := congrFun hw ⟨0, hM⟩
            exact zero_ne_one h01
          exact ⟨u, ⟨huW, hns_g⟩, hgu⟩
        refine ⟨V, hV_open, hx_V, measure_mono_null hsub_g ?_⟩
        exact sard_critical_measure_zero N M hM W hW_open g hg_cd
      -- Lindelof countable subcover
      choose V hV_open hx_V hV_zero using hloc
      obtain ⟨T, hT_count, hT_cov⟩ :=
        TopologicalSpace.isOpen_iUnion_countable (fun p : ↥(Ck k \ Ck (k + 1)) => V p.1 p.2)
          (fun p => hV_open p.1 p.2)
      have hsub_T : f '' (Ck k \ Ck (k + 1)) ⊆
          ⋃ p ∈ T, f '' (Ck k ∩ V p.1 p.2) := by
        rintro _ ⟨x, hx, rfl⟩
        have hx_cov : x ∈ ⋃ p : ↥(Ck k \ Ck (k + 1)), V p.1 p.2 :=
          Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_V x hx⟩
        rw [← hT_cov] at hx_cov
        obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.mp hx_cov
        exact Set.mem_biUnion hpT ⟨x, ⟨hx.1, hxp⟩, rfl⟩
      exact measure_mono_null hsub_T
        ((measure_biUnion_null_iff hT_count).mpr fun p _ => hV_zero p.1 p.2)
    -- Part C: C \ Ck 1 has image of measure 0 (Fubini + IH on (N, M - 1))
    have hPartC : volume (f '' (C \ Ck 1)) = 0 := by
      cases M with
      | zero => omega
      | succ M' =>
        by_cases hM'0 : M' = 0
        · subst hM'0
          have hempty : C \ Ck 1 = ∅ := by
            ext x
            simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
            intro hxC
            refine ⟨hxC, fun j hj1 hjle => ?_⟩
            have hj : j = 1 := by omega
            subst hj
            ext m i
            have hi : i = 0 := Fin.ext (by omega)
            subst hi
            by_contra hne
            apply hxC.2
            intro y
            let v := m 0
            have hv0 : fderiv ℝ f x v 0 ≠ 0 := by simpa [iteratedFDeriv_one_apply] using hne
            refine ⟨(y 0 / fderiv ℝ f x v 0) • v, ?_⟩
            funext k
            have hk : k = 0 := Fin.ext (by omega)
            subst hk
            simp only [map_smul, Pi.smul_apply, smul_eq_mul]
            field_simp [hv0]
          rw [hempty, Set.image_empty, measure_empty]
        · have hM'1 : 1 ≤ M' := Nat.one_le_iff_ne_zero.mpr hM'0
          have hloc : ∀ x ∈ C \ Ck 1,
              ∃ V : Set (Fin (N + 1) → ℝ), IsOpen V ∧ x ∈ V ∧ volume (f '' (C ∩ V)) = 0 := by
            intro x ⟨hxC, hxn⟩
            have hxU : x ∈ U := hxC.1
            have hf_ne : fderiv ℝ f x ≠ 0 := by
              intro h0
              apply hxn
              refine ⟨hxC, fun j hj1 hjle => ?_⟩
              have hj : j = 1 := by omega
              subst hj
              ext m i
              simp [iteratedFDeriv_one_apply, h0]
            have hpart : ∃ (i₀ : Fin (M' + 1)) (j₀ : Fin (N + 1)),
                fderiv ℝ f x (Pi.single j₀ (1 : ℝ)) i₀ ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hf_ne
              ext v i₀
              have hv : v = ∑ j : Fin (N + 1), v j • Pi.single j (1 : ℝ) := by
                funext l; simp [Finset.sum_apply, Pi.single_apply]
              rw [hv, map_sum, Finset.sum_apply]
              refine Finset.sum_eq_zero fun j _ => ?_
              simp [map_smul, hall i₀ j]
            obtain ⟨i₀, j₀, hpart_ne⟩ := hpart
            let w : (Fin (N + 1) → ℝ) → ℝ := fun z => f z i₀
            have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w U :=
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M' + 1) => ℝ) i₀).contDiff.contDiffOn.comp
                hf (Set.mapsTo_univ _ _)
            have hw_deriv : fderiv ℝ w x (Pi.single j₀ 1) ≠ 0 := by
              have hdiff_f : DifferentiableAt ℝ f x :=
                ((hf x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
              have hproj := (ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin (M' + 1) => ℝ) i₀).hasFDerivAt.comp x hdiff_f.hasFDerivAt
              have heq := congrArg (fun L => L (Pi.single j₀ 1)) hproj.fderiv
              simpa [w] using heq.symm ▸ hpart_ne
            let h : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) := fun z => Function.update z j₀ (w z)
            have hh_cd : ContDiffOn ℝ (⊤ : ℕ∞) h U := contDiffOn_update_coord j₀ hw_cd
            let Lh : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ) :=
              shearEquiv (fderiv ℝ w x) j₀ hw_deriv
            have hh_fderiv : HasFDerivAt h (Lh : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) x := by
              have hw_f : HasFDerivAt w (fderiv ℝ w x) x :=
                ((hw_cd x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp) |>.hasFDerivAt
              have h1 := hasFDerivAt_update_coord j₀ hw_f
              have heq : (Lh : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) =
                  ContinuousLinearMap.pi fun j =>
                    if j = j₀ then fderiv ℝ w x else ContinuousLinearMap.proj j := by
                apply ContinuousLinearMap.ext; intro u; funext j
                change shearEquiv (fderiv ℝ w x) j₀ hw_deriv u j = _
                rw [shearEquiv_apply]
                by_cases hj : j = j₀
                · subst hj; simp
                · simp [Function.update, hj]
              rw [heq]
              exact h1
            let e := ((hh_cd x hxU).contDiffAt (hU.mem_nhds hxU)).toOpenPartialHomeomorph h hh_fderiv
              (by simp)
            have hcont_dh : ContinuousOn (fderiv ℝ h) U := by
              have h1 : ContDiffOn ℝ 1 h U :=
                hh_cd.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
              exact (h1.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
                fun z hz => (fderivWithin_of_isOpen hU hz).symm
            let invSet : Set (Fin (N + 1) → ℝ) :=
              {z ∈ U | ∃ eqv : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ),
                (eqv : _ →L[ℝ] _) = fderiv ℝ h z}
            have hinv_open : IsOpen invSet := by
              have hopen_eqv : IsOpen {T : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) |
                  ∃ eqv : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ), (eqv : _ →L[ℝ] _) = T} := by
                rw [isOpen_iff_mem_nhds]
                rintro T ⟨eqv, rfl⟩
                exact eqv.nhds
              exact hcont_dh.isOpen_inter_preimage hU hopen_eqv
            have hx_inv : x ∈ invSet := ⟨hxU, Lh, hh_fderiv.fderiv.symm⟩
            let V0 : Set (Fin (N + 1) → ℝ) := e.source ∩ invSet
            have hV0_open : IsOpen V0 := e.open_source.inter hinv_open
            have hx_V0 : x ∈ V0 := ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hx_inv⟩
            obtain ⟨δ, hδ, hB_sub⟩ := Metric.isOpen_iff.mp hV0_open x hx_V0
            let K : Set (Fin (N + 1) → ℝ) := Metric.closedBall x (δ / 2)
            let V : Set (Fin (N + 1) → ℝ) := Metric.ball x (δ / 2)
            have hKV0 : K ⊆ V0 :=
              (Metric.closedBall_subset_ball (by linarith)).trans hB_sub
            have hKU : K ⊆ U := hKV0.trans fun _ hz => hz.2.1
            have hCK_comp : IsCompact (C ∩ K) :=
              isClosed_critical_in_compact hU hKU (isCompact_closedBall _ _) hf
            have hS_comp : IsCompact (f '' (C ∩ K)) :=
              hCK_comp.image_of_continuousOn (hf.continuousOn.mono fun _ hz => hz.1.1)
            let V' : Set (Fin (N + 1) → ℝ) := e.target ∩ e.symm ⁻¹' V0
            have hV'_open : IsOpen V' := e.isOpen_inter_preimage_symm hV0_open
            have he_symm_cd : ContDiffOn ℝ (⊤ : ℕ∞) e.symm V' := by
              intro y hy
              have hy_inv : e.symm y ∈ invSet := hy.2.2
              obtain ⟨eqv, heqv⟩ := hy_inv.2
              have hf_at : HasFDerivAt e (eqv : _ →L[ℝ] _) (e.symm y) := by
                have hdiff := ((hh_cd (e.symm y) hy_inv.1).contDiffAt
                  (hU.mem_nhds hy_inv.1)).differentiableAt (by simp) |>.hasFDerivAt
                rw [← heqv] at hdiff
                exact hdiff
              exact (e.contDiffAt_symm hy.1 hf_at
                ((hh_cd (e.symm y) hy_inv.1).contDiffAt (hU.mem_nhds hy_inv.1))).contDiffWithinAt
            -- Use Fubini via volume_preserving_piFinSuccAbove on coordinate i₀
            let σ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M' + 1) => ℝ) i₀
            have hmp : MeasurePreserving σ volume volume :=
              MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (M' + 1) => ℝ) i₀
            have hS_meas : MeasurableSet (f '' (C ∩ K)) := hS_comp.measurableSet
            have hS_zero : volume (f '' (C ∩ K)) = 0 := by
              have himg_meas : MeasurableSet (σ '' (f '' (C ∩ K))) :=
                σ.measurableSet_image.mpr hS_meas
              rw [← σ.preimage_image (f '' (C ∩ K)), hmp.measure_preimage himg_meas.nullMeasurableSet]
              rw [Measure.volume_eq_prod, Measure.prod_apply himg_meas]
              refine lintegral_eq_zero_iff (measurable_measure_prodMk_left himg_meas) |>.mpr ?_
              filter_upwards with t
              let ιt : (Fin N → ℝ) → (Fin (N + 1) → ℝ) := Fin.insertNth (α := fun _ => ℝ) j₀ t
              have hιt_cd : ContDiff ℝ (⊤ : ℕ∞) ιt := by
                rw [contDiff_pi]
                intro j
                by_cases hj : j = j₀
                · subst hj; simpa [ιt] using contDiff_const
                · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
                  simpa [ιt, Fin.insertNth_apply_succAbove] using contDiff_apply ℝ ℝ r
              let Wt : Set (Fin N → ℝ) := ιt ⁻¹' V'
              have hWt_open : IsOpen Wt := hV'_open.preimage hιt_cd.continuous
              let gt : (Fin N → ℝ) → (Fin M' → ℝ) := fun u =>
                i₀.removeNth (f (e.symm (ιt u)))
              have hrem_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin (M' + 1) → ℝ => i₀.removeNth y) := by
                rw [contDiff_pi]
                intro r
                simpa [Fin.removeNth_apply] using contDiff_apply ℝ ℝ (i₀.succAbove r)
              have hgt_cd : ContDiffOn ℝ (⊤ : ℕ∞) gt Wt :=
                hrem_cd.contDiffOn.comp
                  ((hf.comp he_symm_cd (fun y hy => hy.2.2.1)).comp hιt_cd.contDiffOn
                    (fun _ hu => hu))
                  (Set.mapsTo_univ _ _)
              have hslice_sub : Prod.mk t ⁻¹' (σ '' (f '' (C ∩ K))) ⊆
                  gt '' {u ∈ Wt | ¬ Function.Surjective (fderiv ℝ gt u)} := by
                intro v hv
                simp only [Set.mem_preimage, Set.mem_image] at hv
                obtain ⟨_, ⟨z, ⟨hzC, hzK⟩, rfl⟩, hσz⟩ := hv
                have hzV0 : z ∈ V0 := hKV0 hzK
                have hz_src : z ∈ e.source := hzV0.1
                have hz_tgt : h z ∈ e.target := e.map_source hz_src
                have hfx : f z = i₀.insertNth t v :=
                  (σ.symm_apply_apply (f z)).symm.trans (congrArg σ.symm hσz)
                have hfz_i0 : f z i₀ = t := by
                  rw [hfx, Fin.insertNth_apply_same]
                have hv_eq : i₀.removeNth (f z) = v := by
                  rw [hfx, Fin.removeNth_insertNth]
                have hhz_j0 : h z j₀ = t := by simp [h, w, hfz_i0]
                let u : Fin N → ℝ := j₀.removeNth (h z)
                have hιu : ιt u = h z := by
                  funext j
                  by_cases hj : j = j₀
                  · subst hj; simp [ιt, hhz_j0]
                  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
                    simp [ιt, u, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
                have hes_hz : e.symm (h z) = z := e.left_inv hz_src
                have huWt : u ∈ Wt := by
                  refine ⟨hιu ▸ hz_tgt, ?_⟩
                  change e.symm (ιt u) ∈ V0
                  rw [hιu, hes_hz]; exact hzV0
                have hgtu : gt u = v := by
                  simp only [gt, hιu, hes_hz]
                  exact hv_eq
                have hns_gt : ¬ Function.Surjective (fderiv ℝ gt u) := by
                  intro hsurj
                  apply hzC.2
                  -- Show fderiv ℝ (f ∘ e.symm) (h z) is surjective, hence fderiv ℝ f z is surjective
                  let F_map : (Fin (N + 1) → ℝ) → (Fin (M' + 1) → ℝ) := fun y => f (e.symm y)
                  have hF_i0 : ∀ y ∈ V', F_map y i₀ = y j₀ := by
                    intro y hy
                    have heq := e.right_inv hy.1
                    have h1 := congrFun heq j₀
                    simpa [F_map, e, h, w] using h1
                  have hy0 : h z ∈ V' := hιu ▸ huWt
                  have hdiff_es : DifferentiableAt ℝ e.symm (h z) :=
                    ((he_symm_cd (h z) hy0).contDiffAt (hV'_open.mem_nhds hy0)).differentiableAt
                      (by simp)
                  have hdiff_f : DifferentiableAt ℝ f z :=
                    ((hf z hzC.1).contDiffAt (hU.mem_nhds hzC.1)).differentiableAt (by simp)
                  have hdiff_F : DifferentiableAt ℝ F_map (h z) := by
                    have h1 : DifferentiableAt ℝ f (e.symm (h z)) := by
                      rwa [hes_hz]
                    exact h1.comp (h z) hdiff_es
                  have hF_deriv_i0 : ∀ dy : Fin (N + 1) → ℝ,
                      (fderiv ℝ F_map (h z) dy) i₀ = dy j₀ := by
                    intro dy
                    have hev : (fun y => F_map y i₀) =ᶠ[𝓝 (h z)] (fun y => y j₀) :=
                      Filter.eventuallyEq_of_mem (hV'_open.mem_nhds hy0) hF_i0
                    have h1 : HasFDerivAt (fun y => F_map y i₀)
                        ((ContinuousLinearMap.proj (R := ℝ)
                          (φ := fun _ : Fin (M' + 1) => ℝ) i₀).comp (fderiv ℝ F_map (h z))) (h z) :=
                      (ContinuousLinearMap.proj (R := ℝ)
                        (φ := fun _ : Fin (M' + 1) => ℝ) i₀).hasFDerivAt.comp (h z)
                        hdiff_F.hasFDerivAt
                    have h2 : HasFDerivAt (fun y => y j₀)
                        (ContinuousLinearMap.proj (R := ℝ)
                          (φ := fun _ : Fin (N + 1) => ℝ) j₀) (h z) :=
                      (ContinuousLinearMap.proj (R := ℝ)
                        (φ := fun _ : Fin (N + 1) => ℝ) j₀).hasFDerivAt
                    have h3 := (h1.congr_of_eventuallyEq hev.symm).unique h2
                    exact congrArg (fun L => L dy) h3
                  have hgt_deriv : ∀ du : Fin N → ℝ,
                      fderiv ℝ gt u du =
                        i₀.removeNth (fderiv ℝ F_map (h z) (Fin.insertNth (α := fun _ => ℝ) j₀ 0 du)) := by
                    intro du
                    let insL : (Fin N → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
                      LinearMap.toContinuousLinearMap
                        { toFun := Fin.insertNth (α := fun _ => ℝ) j₀ 0
                          map_add' := fun a b => by
                            funext j; by_cases hj : j = j₀
                            · subst hj; simp
                            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj; simp
                          map_smul' := fun (c : ℝ) (a : Fin N → ℝ) => by
                            funext j; by_cases hj : j = j₀
                            · subst hj; simp [Pi.smul_apply]
                            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Pi.smul_apply] }
                    have hιt_eq : ((fun _ : Fin N → ℝ => j₀.insertNth t (0 : Fin N → ℝ)) + ⇑insL) = ιt := by
                      funext a j
                      simp only [Pi.add_apply, insL, LinearMap.coe_toContinuousLinearMap',
                        LinearMap.coe_mk, AddHom.coe_mk]
                      by_cases hj : j = j₀
                      · subst hj; simp [ιt]
                      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj; simp [ιt]
                    have hιt_f := (hasFDerivAt_const (j₀.insertNth t (0 : Fin N → ℝ)) u).add insL.hasFDerivAt
                    rw [zero_add, hιt_eq] at hιt_f
                    let remL : (Fin (M' + 1) → ℝ) →L[ℝ] (Fin M' → ℝ) :=
                      LinearMap.toContinuousLinearMap
                        { toFun := i₀.removeNth
                          map_add' := fun a b => by funext r; simp [Fin.removeNth_apply]
                          map_smul' := fun c a => by funext r; simp [Fin.removeNth_apply] }
                    have hF_u : HasFDerivAt F_map (fderiv ℝ F_map (h z)) (ιt u) := by
                      rw [hιu]; exact hdiff_F.hasFDerivAt
                    have hcomp := remL.hasFDerivAt.comp u (hF_u.comp u hιt_f)
                    exact congrArg (fun L => L du) hcomp.fderiv
                  -- Now show fderiv ℝ F_map (h z) is surjective, hence fderiv ℝ f z is surjective
                  intro target
                  let d0 : Fin (N + 1) → ℝ := (target i₀) • Pi.single j₀ (1 : ℝ)
                  let rem_target : Fin M' → ℝ :=
                    i₀.removeNth target - i₀.removeNth (fderiv ℝ F_map (h z) d0)
                  obtain ⟨du, hdu⟩ := hsurj rem_target
                  let dy : Fin (N + 1) → ℝ := d0 + Fin.insertNth (α := fun _ => ℝ) j₀ 0 du
                  have hFdy : fderiv ℝ F_map (h z) dy = target := by
                    funext i
                    by_cases hi : i = i₀
                    · subst hi
                      rw [hF_deriv_i0]
                      simp [dy, d0]
                    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
                      have h1 := congrFun (hdu.symm.trans (hgt_deriv du)) r
                      simp only [rem_target, Pi.sub_apply, Fin.removeNth_apply] at h1
                      simp only [dy, map_add, Pi.add_apply]
                      linarith
                  refine ⟨fderiv ℝ e.symm (h z) dy, ?_⟩
                  have hchain : fderiv ℝ F_map (h z) =
                      (fderiv ℝ f z).comp (fderiv ℝ e.symm (h z)) := by
                    have h1 : DifferentiableAt ℝ f (e.symm (h z)) := by
                      rwa [hes_hz]
                    have hc := fderiv_comp (h z) h1 hdiff_es
                    rwa [hes_hz] at hc
                  have := congrArg (fun L => L dy) hchain
                  exact this.symm.trans hFdy
                exact ⟨u, ⟨huWt, hns_gt⟩, hgtu⟩
              exact measure_mono_null hslice_sub
                (sard_critical_measure_zero N M' hM'1 Wt hWt_open gt hgt_cd)
            refine ⟨V, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
              measure_mono_null ?_ hS_zero⟩
            exact Set.image_mono (Set.inter_subset_inter_right C Metric.ball_subset_closedBall)
          choose V hV_open hx_V hV_zero using hloc
          obtain ⟨T, hT_count, hT_cov⟩ :=
            TopologicalSpace.isOpen_iUnion_countable (fun p : ↥(C \ Ck 1) => V p.1 p.2)
              (fun p => hV_open p.1 p.2)
          have hsub_T : f '' (C \ Ck 1) ⊆ ⋃ p ∈ T, f '' (C ∩ V p.1 p.2) := by
            rintro _ ⟨x, hx, rfl⟩
            have hx_cov : x ∈ ⋃ p : ↥(C \ Ck 1), V p.1 p.2 :=
              Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_V x hx⟩
            rw [← hT_cov] at hx_cov
            obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.mp hx_cov
            exact Set.mem_biUnion hpT ⟨x, ⟨hx.1, hxp⟩, rfl⟩
          exact measure_mono_null hsub_T
            ((measure_biUnion_null_iff hT_count).mpr fun p _ => hV_zero p.1 p.2)
    -- Combine Parts A, B, C
    have hcov_all : C ⊆ (C \ Ck 1) ∪ (⋃ k ∈ Finset.Ico 1 (N + 1), Ck k \ Ck (k + 1)) ∪ Ck (N + 1) := by
      intro x hx
      by_cases h1 : x ∈ Ck 1
      · by_cases hN : x ∈ Ck (N + 1)
        · exact Or.inr hN
        · -- Find largest k in [1, N] with x ∈ Ck k
          have hex : ∃ k, 1 ≤ k ∧ k ≤ N ∧ x ∈ Ck k ∧ x ∉ Ck (k + 1) := by
            have hstep : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → x ∈ Ck 1 → x ∉ Ck m →
                ∃ k, 1 ≤ k ∧ k < m ∧ x ∈ Ck k ∧ x ∉ Ck (k + 1) := by
              intro m
              induction m with
              | zero => intro h; omega
              | succ m ihm =>
                intro hm1 hmle hx1 hxnm
                by_cases hxm : x ∈ Ck m
                · have hmge1 : 1 ≤ m := by
                    by_contra hlt
                    have hm0 : m = 0 := by omega
                    subst hm0; exact hxnm hx1
                  exact ⟨m, hmge1, Nat.lt_succ_self m, hxm, hxnm⟩
                · have hmge1 : 1 ≤ m := by
                    by_contra hlt
                    have hm0 : m = 0 := by omega
                    subst hm0; exact hxnm hx1
                  obtain ⟨k, hk1, hkm, hxk, hxnk⟩ := ihm hmge1 (by omega) hx1 hxm
                  exact ⟨k, hk1, Nat.lt_succ_of_lt hkm, hxk, hxnk⟩
            obtain ⟨k, hk1, hklt, hxk, hxnk⟩ := hstep (N + 1) (by omega) le_rfl h1 hN
            exact ⟨k, hk1, Nat.lt_succ_iff.mp hklt, hxk, hxnk⟩
          obtain ⟨k, hk1, hkN, hxk, hxnk⟩ := hex
          exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hk1, Nat.lt_succ_of_le hkN⟩)
            ⟨hxk, hxnk⟩))
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
    have himg_all : f '' C ⊆ f '' (C \ Ck 1) ∪
        (⋃ k ∈ Finset.Ico 1 (N + 1), f '' (Ck k \ Ck (k + 1))) ∪ f '' Ck (N + 1) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hcov_all hx with (h | h) | h
      · exact Or.inl (Or.inl ⟨x, h, rfl⟩)
      · obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp h
        exact Or.inl (Or.inr (Set.mem_biUnion hk ⟨x, hxk, rfl⟩))
      · exact Or.inr ⟨x, h, rfl⟩
    refine measure_mono_null himg_all ?_
    refine measure_union_null (measure_union_null hPartC ?_) hPartA
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k hk =>
      hPartB k (Finset.mem_Ico.mp hk).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)

/- ============================================================================
   SECTION 3: Symmetric Matrices Supported on G, Duality, and 1 ≤ gcr G ≤ n
   ============================================================================ -/

private def SymG {n : ℕ} (G : Graph n) : Submodule ℝ (Square n) where
  carrier := {K : Square n | Kᵀ = K ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → K i j = 0}
  add_mem' := by
    rintro A B ⟨hAs, hAg⟩ ⟨hBs, hBg⟩
    exact ⟨by simp [Matrix.transpose_add, hAs, hBs], fun i j hij hna => by
      simp [hAg i j hij hna, hBg i j hij hna]⟩
  zero_mem' := ⟨by simp, fun _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro c A ⟨hAs, hAg⟩
    exact ⟨by simp [Matrix.transpose_smul, hAs], fun i j hij hna => by
      simp [hAg i j hij hna]⟩

private noncomputable def symGLiftFun {n : ℕ} (G : Graph n) (v : Specified G → ℝ) : Square n :=
  Matrix.of fun i j =>
    if h : i = j then v ⟨(i, j), Or.inl h⟩
    else @dite ℝ (i < j ∧ G.Adj i j) (Classical.propDecidable _)
      (fun h1 => v ⟨(i, j), Or.inr h1⟩)
      (fun _ => @dite ℝ (j < i ∧ G.Adj j i) (Classical.propDecidable _)
        (fun h2 => v ⟨(j, i), Or.inr h2⟩)
        (fun _ => 0))

private noncomputable def symGLift {n : ℕ} (G : Graph n) : (Specified G → ℝ) →ₗ[ℝ] Square n where
  toFun := symGLiftFun G
  map_add' := fun v w => by
    ext i j
    simp only [symGLiftFun, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' := fun c v => by
    ext i j
    simp only [symGLiftFun, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> simp

private lemma symGLift_apply_diag {n : ℕ} (G : Graph n) (v : Specified G → ℝ) (i : Vertex n) :
    symGLift G v i i = v ⟨(i, i), Or.inl rfl⟩ := by
  simp [symGLift, symGLiftFun]

private lemma symGLift_apply_lt {n : ℕ} (G : Graph n) (v : Specified G → ℝ)
    {i j : Vertex n} (hlt : i < j) (hadj : G.Adj i j) :
    symGLift G v i j = v ⟨(i, j), Or.inr ⟨hlt, hadj⟩⟩ := by
  have hne : i ≠ j := ne_of_lt hlt
  simp only [symGLift, LinearMap.coe_mk, AddHom.coe_mk, symGLiftFun, Matrix.of_apply,
    dif_neg hne, dif_pos (And.intro hlt hadj)]

private lemma symGLift_apply_gt {n : ℕ} (G : Graph n) (v : Specified G → ℝ)
    {i j : Vertex n} (hgt : j < i) (hadj : G.Adj j i) :
    symGLift G v i j = v ⟨(j, i), Or.inr ⟨hgt, hadj⟩⟩ := by
  have hne : i ≠ j := ne_of_gt hgt
  have h1 : ¬ (i < j ∧ G.Adj i j) := fun h => lt_asymm hgt h.1
  simp only [symGLift, LinearMap.coe_mk, AddHom.coe_mk, symGLiftFun, Matrix.of_apply,
    dif_neg hne, dif_neg h1, dif_pos (And.intro hgt hadj)]

private lemma symGLift_apply_nonadj {n : ℕ} (G : Graph n) (v : Specified G → ℝ)
    {i j : Vertex n} (hne : i ≠ j) (hna : ¬ G.Adj i j) :
    symGLift G v i j = 0 := by
  have h1 : ¬ (i < j ∧ G.Adj i j) := fun h => hna h.2
  have h2 : ¬ (j < i ∧ G.Adj j i) := fun h => hna ((G.adj_comm j i).mp h.2)
  simp only [symGLift, LinearMap.coe_mk, AddHom.coe_mk, symGLiftFun, Matrix.of_apply,
    dif_neg hne, dif_neg h1, dif_neg h2]

private def symGScale {n : ℕ} (G : Graph n) : Square n →ₗ[ℝ] (Specified G → ℝ) where
  toFun := fun K ij => if ij.1.1 = ij.1.2 then K ij.1.1 ij.1.2 else 2 * K ij.1.1 ij.1.2
  map_add' := fun A B => by
    funext ij; by_cases h : ij.1.1 = ij.1.2 <;> simp [h]; ring
  map_smul' := fun c A => by
    funext ij; by_cases h : ij.1.1 = ij.1.2 <;> simp [h]; ring

private lemma symGLift_mem_SymG {n : ℕ} (G : Graph n) (v : Specified G → ℝ) :
    symGLift G v ∈ SymG G := by
  constructor
  · ext i j
    simp only [Matrix.transpose_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · by_cases hadj : G.Adj i j
      · rw [symGLift_apply_gt G v hlt hadj, symGLift_apply_lt G v hlt hadj]
      · rw [symGLift_apply_nonadj G v (ne_of_gt hlt) (fun h => hadj ((G.adj_comm j i).mp h)),
          symGLift_apply_nonadj G v (ne_of_lt hlt) hadj]
    · rfl
    · by_cases hadj : G.Adj j i
      · rw [symGLift_apply_lt G v hgt hadj, symGLift_apply_gt G v hgt hadj]
      · rw [symGLift_apply_nonadj G v (ne_of_lt hgt) hadj,
          symGLift_apply_nonadj G v (ne_of_gt hgt) (fun h => hadj ((G.adj_comm i j).mp h))]
  · intro i j hij hna
    exact symGLift_apply_nonadj G v hij hna

private lemma observed_symGLift {n : ℕ} (G : Graph n) (v : Specified G → ℝ) :
    observed G (symGLift G v) = v := by
  funext ⟨⟨i, j⟩, hij⟩
  simp only [observed]
  rcases hij with h | ⟨hlt, hadj⟩
  · cases h
    exact symGLift_apply_diag G v i
  · exact symGLift_apply_lt G v hlt hadj

private lemma symGLift_observed_eq_of_mem {n : ℕ} {G : Graph n} {K : Square n}
    (hK : K ∈ SymG G) : symGLift G (observed G K) = K := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · by_cases hadj : G.Adj i j
    · rw [symGLift_apply_lt G (observed G K) hlt hadj]; rfl
    · rw [symGLift_apply_nonadj G (observed G K) (ne_of_lt hlt) hadj,
        hK.2 i j (ne_of_lt hlt) hadj]
  · rw [symGLift_apply_diag G (observed G K) i]; rfl
  · by_cases hadj : G.Adj j i
    · rw [symGLift_apply_gt G (observed G K) hgt hadj]
      change K j i = K i j
      have := congrFun (congrFun hK.1 i) j
      simpa [Matrix.transpose_apply] using this
    · have hna : ¬ G.Adj i j := fun h => hadj ((G.adj_comm i j).mp h)
      rw [symGLift_apply_nonadj G (observed G K) (ne_of_gt hgt) hna,
        hK.2 i j (ne_of_gt hgt) hna]

private lemma symGScale_injective_on_SymG {n : ℕ} {G : Graph n} {K : Square n}
    (hK : K ∈ SymG G) (h0 : symGScale G K = 0) : K = 0 := by
  rw [← symGLift_observed_eq_of_mem hK]
  have hobs : observed G K = 0 := by
    funext ij
    have h1 := congrFun h0 ij
    simp only [symGScale, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
    by_cases h : ij.1.1 = ij.1.2
    · simpa [observed, h] using h1
    · simp only [if_neg h] at h1
      change K ij.1.1 ij.1.2 = 0
      linarith
  rw [hobs, map_zero]

private lemma symGScale_surjective_from_SymG {n : ℕ} (G : Graph n) (v : Specified G → ℝ) :
    ∃ K ∈ SymG G, symGScale G K = v := by
  let w : Specified G → ℝ := fun ij => if ij.1.1 = ij.1.2 then v ij else v ij / 2
  refine ⟨symGLift G w, symGLift_mem_SymG G w, ?_⟩
  funext ij
  have hobs := congrFun (observed_symGLift G w) ij
  simp only [observed] at hobs
  simp only [symGScale, LinearMap.coe_mk, AddHom.coe_mk, hobs, w]
  by_cases h : ij.1.1 = ij.1.2
  · simp [h]
  · simp only [if_neg h]; ring

private lemma trace_mul_eq_observed_dot_scale {n : ℕ} (G : Graph n) {A K : Square n}
    (hAsym : Aᵀ = A) (hK : K ∈ SymG G) :
    (A * K).trace = ∑ ij : Specified G, observed G A ij * symGScale G K ij := by
  classical
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  have hAK_sym : ∀ i j : Fin n, A i j * K j i = A i j * K i j := fun i j => by
    have := congrFun (congrFun hK.1 i) j
    simp only [Matrix.transpose_apply] at this
    rw [this]
  simp_rw [hAK_sym]
  rw [← Finset.sum_product']
  let S_all : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
  let S_diag := S_all.filter fun p => p.1 = p.2
  let S_lt := S_all.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
  let S_gt := S_all.filter fun p => p.2 < p.1 ∧ G.Adj p.2 p.1
  let S_rest := S_all.filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
  have hpart : S_all = S_diag ∪ S_lt ∪ S_gt ∪ S_rest := by
    ext ⟨i, j⟩
    simp only [S_all, S_diag, S_lt, S_gt, S_rest, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true, true_and, true_iff]
    by_cases h : i = j
    · exact Or.inl (Or.inl (Or.inl h))
    · by_cases hadj : G.Adj i j
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · exact Or.inl (Or.inl (Or.inr ⟨hlt, hadj⟩))
        · exact Or.inl (Or.inr ⟨hgt, (G.adj_comm i j).mp hadj⟩)
      · exact Or.inr ⟨h, hadj⟩
  have hd1 : Disjoint S_diag S_lt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact ne_of_lt (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hd2 : Disjoint (S_diag ∪ S_lt) S_gt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hgt := (Finset.mem_filter.mp h2).2.1
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · exact ne_of_gt hgt (Finset.mem_filter.mp h1a).2
    · exact lt_asymm (Finset.mem_filter.mp h1b).2.1 hgt
  have hd3 : Disjoint (S_diag ∪ S_lt ∪ S_gt) S_rest := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨hne, hna⟩ := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1' | h1c
    · rcases Finset.mem_union.mp h1' with h1a | h1b
      · exact hne (Finset.mem_filter.mp h1a).2
      · exact hna (Finset.mem_filter.mp h1b).2.2
    · exact hna ((G.adj_comm p.2 p.1).mp (Finset.mem_filter.mp h1c).2.2)
  have hS_rest : ∑ p ∈ S_rest, A p.1 p.2 * K p.1 p.2 = 0 :=
    Finset.sum_eq_zero fun p hp => by
      obtain ⟨hne, hna⟩ := (Finset.mem_filter.mp hp).2
      rw [hK.2 p.1 p.2 hne hna, mul_zero]
  have hS_gt : ∑ p ∈ S_gt, A p.1 p.2 * K p.1 p.2 = ∑ p ∈ S_lt, A p.1 p.2 * K p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hadj⟩
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hadj⟩, rfl⟩
    · intro p _
      have hA : A p.1 p.2 = A p.2 p.1 := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hAsym p.2) p.1
      have hK' : K p.1 p.2 = K p.2 p.1 := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hK.1 p.2) p.1
      rw [hA, hK']
  have hlhs : ∑ p ∈ S_all, A p.1 p.2 * K p.1 p.2 =
      (∑ p ∈ S_diag, A p.1 p.2 * K p.1 p.2) + ∑ p ∈ S_lt, A p.1 p.2 * (2 * K p.1 p.2) := by
    rw [hpart, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, hS_rest, add_zero,
      hS_gt, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => by ring
  change ∑ p ∈ S_all, A p.1 p.2 * K p.1 p.2 = _
  rw [hlhs]
  -- Match RHS by splitting Specified G into diagonal and upper-edge parts
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ij : Specified G => ij.1.1 = ij.1.2)]
  congr 1
  · refine Finset.sum_bij (fun p hp => (⟨p, Or.inl (Finset.mem_filter.mp hp).2⟩ : Specified G))
      ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro ij hij
      have heq := (Finset.mem_filter.mp hij).2
      exact ⟨ij.1, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, heq⟩, Subtype.ext rfl⟩
    · intro p hp
      have heq := (Finset.mem_filter.mp hp).2
      simp [observed, symGScale, heq]
  · refine Finset.sum_bij (fun p hp => (⟨p, Or.inr (Finset.mem_filter.mp hp).2⟩ : Specified G))
      ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt (Finset.mem_filter.mp hp).2.1⟩
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro ij hij
      have hne := (Finset.mem_filter.mp hij).2
      have hlt : ij.1.1 < ij.1.2 ∧ G.Adj ij.1.1 ij.1.2 := ij.2.resolve_left hne
      exact ⟨ij.1, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩, Subtype.ext rfl⟩
    · intro p hp
      have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2.1
      simp [observed, symGScale, hne]

private lemma gcr_mem_and_le {n : ℕ} (hn : 0 < n) (G : Graph n) :
    0 < gcr G ∧ gcr G ≤ n ∧
      (interior (observed G '' {M : Square n | Mᵀ = M ∧ M.rank = gcr G})).Nonempty := by
  let gSet : Set ℕ := {r : ℕ | 0 < r ∧
    (interior (observed G '' {M : Square n | Mᵀ = M ∧ M.rank = r})).Nonempty}
  have hn_mem : n ∈ gSet := by
    refine ⟨hn, ?_⟩
    let U : Set (Specified G → ℝ) := {v | (symGLift G v).det ≠ 0}
    have hcont : Continuous (fun v : Specified G → ℝ => (symGLift G v).det) :=
      Continuous.matrix_det (symGLift G).continuous_of_finiteDimensional
    have hUopen : IsOpen U := isOpen_ne.preimage hcont
    have h1_mem : observed G (1 : Square n) ∈ U := by
      have h1 : symGLift G (observed G (1 : Square n)) = 1 :=
        symGLift_observed_eq_of_mem ⟨Matrix.transpose_one, fun i j hij _ => Matrix.one_apply_ne hij⟩
      change (symGLift G (observed G (1 : Square n))).det ≠ 0
      rw [h1, Matrix.det_one]
      exact one_ne_zero
    have hUsub : U ⊆ observed G '' {M : Square n | Mᵀ = M ∧ M.rank = n} := by
      intro v hv
      refine ⟨symGLift G v, ⟨(symGLift_mem_SymG G v).1, ?_⟩, observed_symGLift G v⟩
      have hunit : IsUnit (symGLift G v) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hv)
      simpa [Fintype.card_fin] using Matrix.rank_of_isUnit (symGLift G v) hunit
    exact ⟨observed G (1 : Square n), (interior_maximal hUsub hUopen) h1_mem⟩
  have hmem := Nat.sInf_mem (⟨n, hn_mem⟩ : gSet.Nonempty)
  exact ⟨hmem.1, Nat.sInf_le hn_mem, hmem.2⟩

private noncomputable def sampleEntryCLM {n r : ℕ} (i : Vertex n) (k : Fin r) :
    Samples n r →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => Y i k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

-- Quadratic map Φ_s(X) = observed G (X * diag(s) * Xᵀ)
private def phiMap {n r : ℕ} (G : Graph n) (s : Fin r → ℝ) (X : Samples n r) :
    Specified G → ℝ :=
  observed G (X * Matrix.diagonal s * Xᵀ)

private noncomputable def phiDeriv {n r : ℕ} (G : Graph n) (s : Fin r → ℝ) (X : Samples n r) :
    Samples n r →L[ℝ] (Specified G → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => observed G (H * Matrix.diagonal s * Xᵀ + X * Matrix.diagonal s * Hᵀ)
      map_add' := fun H₁ H₂ => by
        funext ij
        simp only [observed, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, Matrix.add_apply,
          Pi.add_apply]
        ring
      map_smul' := fun c H => by
        funext ij
        simp only [observed, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
        ring }

private lemma phiMap_hasFDerivAt {n r : ℕ} (G : Graph n) (s : Fin r → ℝ) (X : Samples n r) :
    HasFDerivAt (phiMap G s) (phiDeriv G s X) X := by
  have hpi : HasFDerivAt (phiMap G s)
      (ContinuousLinearMap.pi fun ij =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Specified G => ℝ) ij).comp
          (phiDeriv G s X)) X := by
    refine hasFDerivAt_pi.mpr fun ij => ?_
    have hfun : (fun Y : Samples n r => phiMap G s Y ij) =
        fun Y => ∑ k : Fin r, s k * (Y ij.1.1 k * Y ij.1.2 k) := by
      funext Y
      simp only [phiMap, observed, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      have hinner : ∀ k : Fin r,
          (∑ l : Fin r, Y ij.1.1 l * (if l = k then s l else 0)) * Y ij.1.2 k =
            s k * (Y ij.1.1 k * Y ij.1.2 k) := by
        intro k
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro l _ hlk; simp [hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      exact Finset.sum_congr rfl fun k _ => hinner k
    rw [hfun]
    have hterm : ∀ k : Fin r,
        HasFDerivAt (fun Y : Samples n r => s k * (Y ij.1.1 k * Y ij.1.2 k))
          ((s k) • ((X ij.1.2 k) • sampleEntryCLM ij.1.1 k +
            (X ij.1.1 k) • sampleEntryCLM ij.1.2 k)) X := by
      intro k
      have h1 : HasFDerivAt (fun Y : Samples n r => Y ij.1.1 k) (sampleEntryCLM ij.1.1 k) X :=
        (sampleEntryCLM ij.1.1 k).hasFDerivAt
      have h2 : HasFDerivAt (fun Y : Samples n r => Y ij.1.2 k) (sampleEntryCLM ij.1.2 k) X :=
        (sampleEntryCLM ij.1.2 k).hasFDerivAt
      have hsmul := (h1.mul h2).const_mul (s k)
      have hlin_eq : (s k) • ((X ij.1.2 k) • sampleEntryCLM ij.1.1 k +
            (X ij.1.1 k) • sampleEntryCLM ij.1.2 k) =
          s k • (X ij.1.1 k • sampleEntryCLM ij.1.2 k +
            X ij.1.2 k • sampleEntryCLM ij.1.1 k) := by
        apply ContinuousLinearMap.ext; intro H
        simp [sampleEntryCLM, smul_eq_mul]; ring
      rw [hlin_eq]
      exact hsmul
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun k _ => hterm k
    have hfun_sum : (fun Y : Samples n r => ∑ k : Fin r, s k * (Y ij.1.1 k * Y ij.1.2 k)) =
        ∑ k : Fin r, fun Y : Samples n r => s k * (Y ij.1.1 k * Y ij.1.2 k) := by
      funext Y; simp [Finset.sum_apply]
    have hder_sum : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Specified G => ℝ) ij).comp
          (phiDeriv G s X) =
        ∑ k : Fin r, (s k) • ((X ij.1.2 k) • sampleEntryCLM ij.1.1 k +
          (X ij.1.1 k) • sampleEntryCLM ij.1.2 k) := by
      apply ContinuousLinearMap.ext; intro H
      have hclm : ∀ (a : Vertex n) (b : Fin r), sampleEntryCLM a b H = H a b := fun _ _ => rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, phiDeriv,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, observed,
        Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        _root_.sum_apply, _root_.smul_apply, _root_.add_apply, hclm, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (∑ l : Fin r, H ij.1.1 l * (if l = k then s l else 0)) = H ij.1.1 k * s k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      have h2 : (∑ l : Fin r, X ij.1.1 l * (if l = k then s l else 0)) = X ij.1.1 k * s k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      rw [h1, h2]
      ring
    rw [hfun_sum, hder_sum]
    exact hsum
  have heq : (ContinuousLinearMap.pi fun ij =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Specified G => ℝ) ij).comp
        (phiDeriv G s X)) = phiDeriv G s X := by
    apply ContinuousLinearMap.ext; intro H; funext ij; rfl
  rwa [heq] at hpi

private lemma phiMap_contDiff {n r : ℕ} (G : Graph n) (s : Fin r → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (phiMap G s) := by
  rw [contDiff_pi]
  intro ij
  have hfun : (fun Y : Samples n r => phiMap G s Y ij) =
      fun Y => ∑ k : Fin r, s k * (Y ij.1.1 k * Y ij.1.2 k) := by
    funext Y
    simp only [phiMap, observed, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro l _ hlk; simp [hlk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [hfun]
  refine ContDiff.sum fun k _ => ?_
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun Y : Samples n r => Y ij.1.1 k) :=
    (sampleEntryCLM ij.1.1 k).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun Y : Samples n r => Y ij.1.2 k) :=
    (sampleEntryCLM ij.1.2 k).contDiff
  exact contDiff_const.mul (h1.mul h2)

private lemma linearMap_surjective_iff_orth {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] (L : E →ₗ[ℝ] (ι → ℝ)) :
    Function.Surjective L ↔ ∀ v : ι → ℝ, (∀ x : E, ∑ i : ι, L x i * v i = 0) → v = 0 := by
  constructor
  · intro hsurj v hv
    obtain ⟨x, hx⟩ := hsurj v
    have hsum : ∑ i : ι, (v i) ^ 2 = 0 := by
      have := hv x
      rw [hx] at this
      simpa [sq] using this
    funext i
    have hsq0 : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq0
  · intro horth
    rw [← LinearMap.range_eq_top]
    by_contra hne
    -- Use inner product space EuclideanSpace ℝ ι to find a nonzero orthogonal vector
    let e := EuclideanSpace.equiv ι ℝ
    let W : Submodule ℝ (EuclideanSpace ℝ ι) := (LinearMap.range L).map e.symm.toLinearMap
    have hWne : W ≠ ⊤ := by
      intro htop
      apply hne
      rw [eq_top_iff]
      intro y _
      have hy : e.symm y ∈ W := htop ▸ Submodule.mem_top
      obtain ⟨z, hz, hze⟩ := Submodule.mem_map.mp hy
      have : z = y := e.symm.injective hze
      exact this ▸ hz
    have hWperp : Wᗮ ≠ ⊥ := by
      intro hbot
      apply hWne
      simpa [hbot] using W.orthogonal_orthogonal.symm
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWperp
    have hv0 : e w = 0 := by
      apply horth (e w)
      intro x
      have hxW : e.symm (L x) ∈ W := Submodule.mem_map.mpr ⟨L x, LinearMap.mem_range_self L x, rfl⟩
      have h0 : @inner ℝ _ _ (e.symm (L x)) w = 0 := (Submodule.mem_orthogonal W w).mp hwW _ hxW
      rw [PiLp.inner_apply] at h0
      simpa [e, RCLike.inner_apply, mul_comm] using h0
    exact hw0 (e.injective (hv0.trans (map_zero e).symm))

private lemma phiMap_fderiv_surjective_iff {n r : ℕ} (G : Graph n) (s : Fin r → ℝ)
    (hs : ∀ k, s k ≠ 0) (X : Samples n r) :
    Function.Surjective (fderiv ℝ (phiMap G s) X) ↔
      ∀ K ∈ SymG G, K * X = 0 → K = 0 := by
  rw [(phiMap_hasFDerivAt G s X).fderiv]
  change Function.Surjective (phiDeriv G s X).toLinearMap ↔ _
  rw [linearMap_surjective_iff_orth]
  have hpair : ∀ (H : Samples n r) (K : Square n), K ∈ SymG G →
      (∑ ij : Specified G, (phiDeriv G s X).toLinearMap H ij * symGScale G K ij) =
        2 * ∑ i : Fin n, ∑ k : Fin r, H i k * (K * X * Matrix.diagonal s) i k := by
    intro H K hK
    let A : Square n := H * Matrix.diagonal s * Xᵀ + X * Matrix.diagonal s * Hᵀ
    have hAsym : Aᵀ = A := by
      simp only [A, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [add_comm]
    have h1 := trace_mul_eq_observed_dot_scale G hAsym hK
    change (∑ ij : Specified G, observed G A ij * symGScale G K ij) = _
    rw [← h1]
    have htr1 : (X * (Matrix.diagonal s * (Hᵀ * K))).trace =
        (H * (Matrix.diagonal s * (Xᵀ * K))).trace := by
      rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        hK.1, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm K (H * (Matrix.diagonal s * Xᵀ))]
      simp only [Matrix.mul_assoc]
    have htr2 : (A * K).trace = 2 * (H * (Matrix.diagonal s * Xᵀ * K)).trace := by
      simp only [A, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc, htr1]
      ring
    rw [htr2]
    congr 1
    rw [Matrix.trace]
    simp only [Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hmat : (Matrix.diagonal s * Xᵀ * K)ᵀ = K * X * Matrix.diagonal s := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        hK.1, Matrix.mul_assoc]
    have h := congrFun (congrFun hmat i) k
    exact (Matrix.transpose_apply (Matrix.diagonal s * Xᵀ * K) i k).symm.trans h
  constructor
  · intro hsurj K hK hKX
    apply symGScale_injective_on_SymG hK
    apply hsurj (symGScale G K)
    intro H
    rw [hpair H K hK, hKX, Matrix.zero_mul]
    simp
  · intro hinj v hv
    obtain ⟨K, hK, rfl⟩ := symGScale_surjective_from_SymG G v
    have hKXD : K * X * Matrix.diagonal s = 0 := by
      ext i k
      let H : Samples n r := Matrix.single i k 1
      have h0 := hv H
      rw [hpair H K hK] at h0
      have hsum : ∑ a : Fin n, ∑ b : Fin r, H a b * (K * X * Matrix.diagonal s) a b =
          (K * X * Matrix.diagonal s) i k := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single k]
          · simp [H]
          · intro b _ hbk; simp [H, Matrix.single, hbk.symm]
          · intro h; exact (h (Finset.mem_univ k)).elim
        · intro a _ hai
          refine Finset.sum_eq_zero fun b _ => by simp [H, Matrix.single, hai.symm]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hsum] at h0
      simp only [Matrix.zero_apply]
      linarith
    have hKX : K * X = 0 := by
      ext i k
      have h := congrFun (congrFun hKXD i) k
      simp only [Matrix.mul_diagonal, Matrix.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right (hs k)
    rw [hinj K hK hKX, map_zero]

private lemma rank_diagonal_eq_card {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).rank = #{i : Fin n | d i ≠ 0} := by
  classical
  have hrange : LinearMap.range (Matrix.diagonal d).mulVecLin =
      Submodule.span ℝ (Set.range fun i : {i : Fin n // d i ≠ 0} => Pi.single i.1 (1 : ℝ)) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hy : Matrix.diagonal d *ᵥ x =
          ∑ i : Fin n, (d i * x i) • Pi.single i (1 : ℝ) := by
        funext j; simp [Matrix.mulVec_diagonal, Finset.sum_apply, Pi.single_apply]
      change Matrix.diagonal d *ᵥ x ∈ _
      rw [hy]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : d i = 0
      · simp [hi]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      refine ⟨(d i)⁻¹ • Pi.single i (1 : ℝ), ?_⟩
      change Matrix.diagonal d *ᵥ ((d i)⁻¹ • Pi.single i (1 : ℝ)) = Pi.single i (1 : ℝ)
      funext j
      by_cases hj : j = i
      · subst hj; simp [Matrix.mulVec_diagonal, hi]
      · simp [Matrix.mulVec_diagonal, hj]
  have hli : LinearIndependent ℝ (fun i : {i : Fin n // d i ≠ 0} =>
      Pi.single (M := fun _ : Fin n => ℝ) i.1 (1 : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrFun hc i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro j _ hji
      have : i.1 ≠ j.1 := fun heq => hji (Subtype.ext heq.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [Matrix.rank, hrange, finrank_span_eq_card hli]
  simpa using (Fintype.card_subtype (fun i : Fin n => d i ≠ 0))

private lemma exists_sign_factor_of_symm_rank {n r : ℕ} {M : Square n}
    (hM : Mᵀ = M) (hr : M.rank = r) :
    ∃ (s : Fin r → Bool) (U : Samples n r),
      M = U * Matrix.diagonal (fun k => if s k then (1 : ℝ) else -1) * Uᵀ := by
  classical
  have hH : M.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  let Q : Square n := hH.eigenvectorUnitary.1
  let e : Fin n → ℝ := hH.eigenvalues
  have hspec : M = Q * Matrix.diagonal e * Qᵀ := by
    have h1 := hH.spectral_theorem
    simpa [Q, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hQunit : IsUnit Q := by
    have h1 : Q * Qᵀ = 1 := by
      have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have h2 : Qᵀ * Q = 1 := by
      have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    exact ⟨⟨Q, Qᵀ, h1, h2⟩, rfl⟩
  have hrank_eq : M.rank = (Matrix.diagonal e).rank := by
    rw [hspec]
    have hmul1 : (Q * Matrix.diagonal e * Qᵀ).rank = (Q * Matrix.diagonal e).rank := by
      have hQT : IsUnit Qᵀ := by
        obtain ⟨u, hu⟩ := hQunit
        refine ⟨⟨Qᵀ, (↑u⁻¹ : Square n)ᵀ, ?_, ?_⟩, rfl⟩
        · rw [← Matrix.transpose_mul, ← hu, u.inv_mul, Matrix.transpose_one]
        · rw [← Matrix.transpose_mul, ← hu, u.mul_inv, Matrix.transpose_one]
      exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hQT)
    rw [hmul1]
    exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hQunit)
  have hcard : Fintype.card {i : Fin n // e i ≠ 0} = r := by
    rw [Fintype.card_subtype, ← rank_diagonal_eq_card, ← hrank_eq, hr]
  let σ : Fin r ≃ {i : Fin n // e i ≠ 0} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let s : Fin r → Bool := fun k => decide (0 < e (σ k).1)
  let U : Samples n r := Matrix.of fun i k => Q i (σ k).1 * Real.sqrt |e (σ k).1|
  refine ⟨s, U, ?_⟩
  rw [hspec]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, U, Matrix.of_apply]
  have hlhs : ∑ l : Fin n, (∑ a : Fin n, Q i a * (if a = l then e a else 0)) * Q j l =
      ∑ l : Fin n, Q i l * e l * Q j l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single l]
    · simp
    · intro a _ hal; simp [hal]
    · intro h; exact (h (Finset.mem_univ l)).elim
  have hrhs : ∑ k : Fin r,
      (∑ b : Fin r, Q i (σ b).1 * Real.sqrt |e (σ b).1| *
        (if b = k then (if s b then (1 : ℝ) else -1) else 0)) *
      (Q j (σ k).1 * Real.sqrt |e (σ k).1|) =
      ∑ k : Fin r, Q i (σ k).1 * e (σ k).1 * Q j (σ k).1 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      have hsq : Real.sqrt |e (σ k).1| * Real.sqrt |e (σ k).1| = |e (σ k).1| :=
        Real.mul_self_sqrt (abs_nonneg _)
      have hsgn : (if s k then (1 : ℝ) else -1) * |e (σ k).1| = e (σ k).1 := by
        dsimp [s]
        by_cases hpos : 0 < e (σ k).1
        · simp [hpos, abs_of_pos hpos]
        · have hneg : e (σ k).1 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (σ k).2
          simp [hpos, abs_of_neg hneg]
      calc Q i (σ k).1 * Real.sqrt |e (σ k).1| * (if s k then 1 else -1) *
              (Q j (σ k).1 * Real.sqrt |e (σ k).1|)
          = Q i (σ k).1 * ((if s k then 1 else -1) *
              (Real.sqrt |e (σ k).1| * Real.sqrt |e (σ k).1|)) * Q j (σ k).1 := by ring
        _ = Q i (σ k).1 * e (σ k).1 * Q j (σ k).1 := by rw [hsq, hsgn]
    · intro b _ hbk; simp [hbk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [hlhs, hrhs]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n => e l ≠ 0)]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin n => ¬ e l ≠ 0), Q i l * e l * Q j l = 0 :=
    Finset.sum_eq_zero fun l hl => by
      have h0 : e l = 0 := not_not.mp (Finset.mem_filter.mp hl).2
      simp [h0]
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun (k : Fin r) _ => (σ k).1) ?_ ?_ ?_ ?_).symm
  · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (σ k).2⟩
  · intro k₁ _ k₂ _ h; exact σ.injective (Subtype.ext h)
  · intro l hl; exact ⟨σ.symm ⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, by simp⟩
  · intro k _; rfl

/- ============================================================================
   SECTION 4: Part 1 — mlt G ≤ gcr G (and 1 ≤ mlt G)
   ============================================================================ -/

private lemma exists_injective_sample_of_gcr {n : ℕ} (hn : 0 < n) (G : Graph n) :
    ∃ U₀ : Samples n (gcr G), ∀ K ∈ SymG G, K * U₀ = 0 → K = 0 := by
  classical
  let r := gcr G
  obtain ⟨hr_pos, _, hint⟩ := gcr_mem_and_le hn G
  let M := Fintype.card (Specified G)
  have hM1 : 1 ≤ M :=
    Fintype.card_pos_iff.mpr ⟨⟨(⟨0, hn⟩, ⟨0, hn⟩), Or.inl rfl⟩⟩
  let eSpec : Specified G ≃ Fin M := Fintype.equivFin (Specified G)
  let eOut : (Specified G → ℝ) ≃L[ℝ] (Fin M → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ eSpec.symm).toContinuousLinearEquiv
  let eInLin : Samples n r ≃ₗ[ℝ] (Fin (n * r) → ℝ) :=
    { toFun := fun X idx => X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      invFun := fun x => Matrix.of fun i k => x (finProdFinEquiv (i, k))
      left_inv := fun X => by ext i k; simp
      right_inv := fun x => by
        funext idx
        simp only [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eIn : Samples n r ≃L[ℝ] (Fin (n * r) → ℝ) := eInLin.toContinuousLinearEquiv
  have hvol_pos : (0 : ENNReal) <
      volume (eOut '' (observed G '' {A : Square n | Aᵀ = A ∧ A.rank = r})) := by
    have hopen : IsOpen (eOut '' interior (observed G '' {A : Square n | Aᵀ = A ∧ A.rank = r})) :=
      eOut.toHomeomorph.isOpenMap _ isOpen_interior
    have hne : (eOut '' interior (observed G '' {A : Square n | Aᵀ = A ∧ A.rank = r})).Nonempty :=
      hint.image _
    exact lt_of_lt_of_le (hopen.measure_pos volume hne)
      (measure_mono (Set.image_mono interior_subset))
  have hcov : eOut '' (observed G '' {A : Square n | Aᵀ = A ∧ A.rank = r}) ⊆
      ⋃ s : Fin r → Bool, Set.range (fun x : Fin (n * r) → ℝ =>
        eOut (phiMap G (fun k => if s k then (1 : ℝ) else -1) (eIn.symm x))) := by
    rintro _ ⟨_, ⟨A, ⟨hAsym, hArank⟩, rfl⟩, rfl⟩
    obtain ⟨s, U, hU⟩ := exists_sign_factor_of_symm_rank hAsym hArank
    refine Set.mem_iUnion.mpr ⟨s, eIn U, ?_⟩
    simp [phiMap, hU]
  have hex_s : ∃ s : Fin r → Bool,
      volume (Set.range (fun x : Fin (n * r) → ℝ =>
        eOut (phiMap G (fun k => if s k then (1 : ℝ) else -1) (eIn.symm x)))) ≠ 0 := by
    by_contra hall
    have h0 : ∀ s : Fin r → Bool,
        volume (Set.range (fun x : Fin (n * r) → ℝ =>
          eOut (phiMap G (fun k => if s k then (1 : ℝ) else -1) (eIn.symm x)))) = 0 := by
      intro s; by_contra hne; exact hall ⟨s, hne⟩
    have hzero : volume (eOut '' (observed G '' {A : Square n | Aᵀ = A ∧ A.rank = r})) = 0 :=
      measure_mono_null hcov (measure_iUnion_null h0)
    exact hvol_pos.ne' hzero
  obtain ⟨s, hs_pos⟩ := hex_s
  let sR : Fin r → ℝ := fun k => if s k then (1 : ℝ) else -1
  have hsR : ∀ k, sR k ≠ 0 := fun k => by dsimp [sR]; split_ifs <;> norm_num
  let f : (Fin (n * r) → ℝ) → (Fin M → ℝ) := fun x => eOut (phiMap G sR (eIn.symm x))
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f Set.univ :=
    (eOut.contDiff.comp ((phiMap_contDiff G sR).comp eIn.symm.contDiff)).contDiffOn
  have hex_x : ∃ x : Fin (n * r) → ℝ, Function.Surjective (fderiv ℝ f x) := by
    by_contra hall
    have hall' : ∀ x : Fin (n * r) → ℝ, ¬ Function.Surjective (fderiv ℝ f x) :=
      fun x hx => hall ⟨x, hx⟩
    have hrange : Set.range f = f '' {x ∈ Set.univ | ¬ Function.Surjective (fderiv ℝ f x)} := by
      ext y; simp [hall']
    rw [hrange] at hs_pos
    exact hs_pos (sard_critical_measure_zero (n * r) M hM1 Set.univ isOpen_univ f hf_cd)
  obtain ⟨x₀, hx₀⟩ := hex_x
  refine ⟨eIn.symm x₀, ?_⟩
  rw [← phiMap_fderiv_surjective_iff G sR hsR (eIn.symm x₀)]
  have hchain : fderiv ℝ f x₀ =
      (eOut : _ →L[ℝ] _).comp ((fderiv ℝ (phiMap G sR) (eIn.symm x₀)).comp
        (eIn.symm : _ →L[ℝ] _)) := by
    have h1 := (phiMap_hasFDerivAt G sR (eIn.symm x₀)).comp x₀ eIn.symm.hasFDerivAt
    have h2 := eOut.hasFDerivAt.comp x₀ h1
    change fderiv ℝ (eOut ∘ phiMap G sR ∘ eIn.symm) x₀ = _
    rw [h2.fderiv, (phiMap_hasFDerivAt G sR (eIn.symm x₀)).fderiv]; rfl
  rw [hchain] at hx₀
  intro y
  obtain ⟨v, hv⟩ := hx₀ (eOut y)
  exact ⟨eIn.symm v, eOut.injective hv⟩

private lemma ae_injective_sample_of_exists {n r : ℕ} (G : Graph n)
    (U₀ : Samples n r) (hU₀ : ∀ K ∈ SymG G, K * U₀ = 0 → K = 0) :
    ∀ᵐ X ∂(volume : Measure (Vertex n → Fin r → ℝ)),
      ∀ K ∈ SymG G, K * (Matrix.of X) = 0 → K = 0 := by
  classical
  let m := Fintype.card (Specified G)
  let eSpec : Fin m ≃ Specified G := (Fintype.equivFin (Specified G)).symm
  let B : Fin m → Square n := fun a => symGLift G (Pi.single (eSpec a) 1)
  have hB_mem : ∀ a, B a ∈ SymG G := fun a => symGLift_mem_SymG G _
  -- Build polynomial Gram matrix entries in MvPolynomial (Fin (n * r)) ℝ
  let varAt : Fin n → Fin r → MvPolynomial (Fin (n * r)) ℝ :=
    fun i k => MvPolynomial.X (finProdFinEquiv (i, k))
  let entryPoly : Fin m → Fin n → Fin r → MvPolynomial (Fin (n * r)) ℝ :=
    fun a i k => ∑ j : Fin n, MvPolynomial.C (B a i j) * varAt j k
  let gramPoly : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (n * r)) ℝ) :=
    Matrix.of fun a b => ∑ i : Fin n, ∑ k : Fin r, entryPoly a i k * entryPoly b i k
  let P : MvPolynomial (Fin (n * r)) ℝ := gramPoly.det
  let flat : Samples n r → (Fin (n * r) → ℝ) := fun X idx => X (finProdFinEquiv.symm idx).1
    (finProdFinEquiv.symm idx).2
  have heval_entry : ∀ (X : Samples n r) (a : Fin m) (i : Fin n) (k : Fin r),
      MvPolynomial.aeval (flat X) (entryPoly a i k) = (B a * X) i k := by
    intro X a i k
    simp only [entryPoly, map_sum, map_mul, MvPolynomial.aeval_C, varAt, MvPolynomial.aeval_X,
      flat, Equiv.symm_apply_apply, Matrix.mul_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have heval_gram : ∀ (X : Samples n r) (a b : Fin m),
      MvPolynomial.aeval (flat X) (gramPoly a b) =
        ∑ i : Fin n, ∑ k : Fin r, (B a * X) i k * (B b * X) i k := by
    intro X a b
    simp only [gramPoly, Matrix.of_apply, map_sum, map_mul, heval_entry]
  have heval_P : ∀ X : Samples n r,
      MvPolynomial.aeval (flat X) P =
        (Matrix.of fun a b : Fin m =>
          ∑ i : Fin n, ∑ k : Fin r, (B a * X) i k * (B b * X) i k).det := by
    intro X
    change (MvPolynomial.aeval (flat X)).toRingHom gramPoly.det = _
    rw [RingHom.map_det (MvPolynomial.aeval (flat X)).toRingHom gramPoly]
    congr 1; ext a b
    simpa [Matrix.map_apply] using heval_gram X a b
  have hdet_ne_iff : ∀ X : Samples n r,
      MvPolynomial.aeval (flat X) P ≠ 0 ↔ ∀ K ∈ SymG G, K * X = 0 → K = 0 := by
    intro X
    let Gmat : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun a b => ∑ i : Fin n, ∑ k : Fin r, (B a * X) i k * (B b * X) i k
    have hquad : ∀ c : Fin m → ℝ,
        c ⬝ᵥ (Gmat *ᵥ c) = ∑ i : Fin n, ∑ k : Fin r, ((∑ a : Fin m, c a • B a) * X) i k ^ 2 := by
      intro c
      have h1 : ∀ i k, ((∑ a : Fin m, c a • B a) * X) i k = ∑ a : Fin m, c a * (B a * X) i k := by
        intro i k
        rw [Matrix.sum_mul]
        simp [Matrix.sum_apply, Matrix.smul_mul]
      have hlhs : c ⬝ᵥ (Gmat *ᵥ c) =
          ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin n, ∑ k : Fin r,
            c a * (B a * X) i k * (c b * (B b * X) i k) := by
        simp only [dotProduct, Matrix.mulVec, Gmat, Matrix.of_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hrhs : ∑ i : Fin n, ∑ k : Fin r, ((∑ a : Fin m, c a • B a) * X) i k ^ 2 =
          ∑ i : Fin n, ∑ k : Fin r, ∑ a : Fin m, ∑ b : Fin m,
            c a * (B a * X) i k * (c b * (B b * X) i k) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [h1 i k, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      rw [hlhs, hrhs]
      calc ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin n, ∑ k : Fin r,
              c a * (B a * X) i k * (c b * (B b * X) i k)
          = ∑ a : Fin m, ∑ i : Fin n, ∑ b : Fin m, ∑ k : Fin r,
              c a * (B a * X) i k * (c b * (B b * X) i k) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ a : Fin m, ∑ b : Fin m, ∑ k : Fin r,
              c a * (B a * X) i k * (c b * (B b * X) i k) := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ a : Fin m, ∑ k : Fin r, ∑ b : Fin m,
              c a * (B a * X) i k * (c b * (B b * X) i k) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ k : Fin r, ∑ a : Fin m, ∑ b : Fin m,
              c a * (B a * X) i k * (c b * (B b * X) i k) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [heval_P X]
    change Gmat.det ≠ 0 ↔ _
    constructor
    · intro hdet K hK hKX
      let c : Fin m → ℝ := fun a => observed G K (eSpec a)
      have hKeq : K = ∑ a : Fin m, c a • B a := by
        rw [← symGLift_observed_eq_of_mem hK]
        have hobs : observed G K = ∑ a : Fin m, c a • Pi.single (eSpec a) (1 : ℝ) := by
          funext ij
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, c]
          rw [Finset.sum_eq_single (eSpec.symm ij)]
          · simp
          · intro a _ ha
            have : ij ≠ eSpec a := fun h => ha (eSpec.injective (by simp [h]))
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hobs, map_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [map_smul]
      have hGmul : Gmat *ᵥ c = 0 := by
        funext a
        simp only [Matrix.mulVec, dotProduct, Gmat, Matrix.of_apply, Pi.zero_apply]
        have hswap : ∑ b : Fin m, (∑ i : Fin n, ∑ k : Fin r, (B a * X) i k * (B b * X) i k) * c b =
            ∑ i : Fin n, ∑ k : Fin r, (B a * X) i k * ((∑ b : Fin m, c b • B b) * X) i k := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by simp [Matrix.smul_mul]; ring
        rw [hswap, ← hKeq, hKX]
        simp
      have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hGmul
      rw [hKeq, hc0]
      simp
    · intro hinj
      by_contra hdet0
      obtain ⟨c, hc0, hGmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hq0 := hquad c
      rw [hGmul, dotProduct_zero] at hq0
      have hsum0 : ∑ i : Fin n, ∑ k : Fin r, ((∑ a : Fin m, c a • B a) * X) i k ^ 2 = 0 :=
        hq0.symm
      have hKX : (∑ a : Fin m, c a • B a) * X = 0 := by
        ext i k
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
          Finset.sum_nonneg fun k' _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
        have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ => sq_nonneg _).mp hi k (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp hk
      have hKmem : (∑ a : Fin m, c a • B a) ∈ SymG G :=
        Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hB_mem a)
      have hK0 := hinj _ hKmem hKX
      apply hc0
      funext a
      have h1 := congrFun (congrArg (observed G) hK0) (eSpec a)
      simp only [observed, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h1
      have hBobs : ∀ b : Fin m, B b (eSpec a).1.1 (eSpec a).1.2 =
          if eSpec a = eSpec b then 1 else 0 := fun b => by
        have := congrFun (observed_symGLift G (Pi.single (eSpec b) (1 : ℝ))) (eSpec a)
        simpa [B, observed, Pi.single_apply] using this
      simp_rw [hBobs] at h1
      rw [Finset.sum_eq_single a] at h1
      · simpa using h1
      · intro b _ hba
        have : eSpec a ≠ eSpec b := fun h => hba (eSpec.injective h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_univ a)).elim
  have hP0 : P ≠ 0 := by
    intro h0
    have := (hdet_ne_iff U₀).mpr hU₀
    rw [h0, map_zero] at this
    exact this rfl
  -- Pull back measure zero from Fin (n * r) → ℝ to Vertex n → Fin r → ℝ
  let eCur : (Vertex n → Fin r → ℝ) ≃ᵐ (Fin (n * r) → ℝ) :=
    { toFun := fun X idx => X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      invFun := fun x i k => x (finProdFinEquiv (i, k))
      left_inv := fun X => by funext i k; simp
      right_inv := fun x => by
        funext idx
        simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      measurable_toFun := measurable_pi_iff.mpr fun idx =>
        (measurable_pi_apply (finProdFinEquiv.symm idx).2).comp
          (measurable_pi_apply (finProdFinEquiv.symm idx).1)
      measurable_invFun := measurable_pi_iff.mpr fun i =>
        measurable_pi_iff.mpr fun k => measurable_pi_apply (finProdFinEquiv (i, k)) }
  have hmp : MeasurePreserving eCur volume volume := by
    refine ⟨eCur.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply eCur.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eCur ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : Vertex n => Set.univ.pi fun k : Fin r => s (finProdFinEquiv (i, k)) := by
      ext X
      simp only [Set.mem_preimage, Set.mem_univ_pi, eCur, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h i k; simpa using h (finProdFinEquiv (i, k))
      · intro h idx
        have h1 := h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
        have h2 : finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2) = idx := by
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
        rwa [h2] at h1
    rw [hpre, MeasureTheory.volume_pi_pi]
    simp_rw [MeasureTheory.volume_pi_pi]
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv finProdFinEquiv
      (fun x : Vertex n × Fin r => volume (s (finProdFinEquiv x)))
      (fun y : Fin (n * r) => volume (s y)) (fun _ => rfl)
  have heCur_eq : ∀ X : Vertex n → Fin r → ℝ, eCur X = flat (Matrix.of X) := fun _ => rfl
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
  have hsub : {X : Vertex n → Fin r → ℝ | ¬ ∀ K ∈ SymG G, K * (Matrix.of X) = 0 → K = 0} ⊆
      eCur ⁻¹' {x : Fin (n * r) → ℝ | MvPolynomial.aeval x P = 0} := by
    intro X hX
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, heCur_eq]
    by_contra hne
    exact hX ((hdet_ne_iff (Matrix.of X)).mp hne)
  have hmeas_z : MeasurableSet {x : Fin (n * r) → ℝ | MvPolynomial.aeval x P = 0} := by
    have hcont : Continuous (fun x : Fin (n * r) → ℝ => MvPolynomial.aeval x P) := by
      simp_rw [mvPolynomial_aeval_eq_eval]
      exact MvPolynomial.continuous_eval P
    exact (isClosed_singleton.preimage hcont).measurableSet
  refine measure_mono_null hsub ?_
  rw [hmp.measure_preimage hmeas_z.nullMeasurableSet]
  exact mvPolynomial_zeroSet_volume_zero (n * r) P hP0

private lemma isOpen_posDef_affine {n : ℕ} (hn : 0 < n) (G : Graph n) (M : Square n) (hMsym : Mᵀ = M) :
    IsOpen {y : Specified G → ℝ | (symGLift G y + M).PosDef} := by
  rw [Metric.isOpen_iff]
  intro y₀ hy₀
  let A₀ : Square n := symGLift G y₀ + M
  let S : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1
  have hScomp : IsCompact S := isCompact_sphere 0 1
  have hSne : S.Nonempty := ⟨fun _ => 1, by
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp [Finset.sup_const Finset.univ_nonempty]⟩
  have hq_cont : Continuous (fun v : Fin n → ℝ => v ⬝ᵥ (A₀ *ᵥ v)) := by
    have : (fun v : Fin n → ℝ => v ⬝ᵥ (A₀ *ᵥ v)) =
        fun v => ∑ i : Fin n, ∑ j : Fin n, v i * A₀ i j * v j := by
      funext v
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  obtain ⟨v₀, hv₀S, hv₀min⟩ := hScomp.exists_isMinOn hSne hq_cont.continuousOn
  have hv₀ne : v₀ ≠ 0 := by
    intro h0
    have h1 := Metric.mem_sphere.mp hv₀S
    rw [h0, dist_self] at h1
    exact zero_ne_one h1
  let δ : ℝ := v₀ ⬝ᵥ (A₀ *ᵥ v₀)
  have hδ : 0 < δ := by
    simpa [δ] using hy₀.dotProduct_mulVec_pos hv₀ne
  let ε : ℝ := δ / ((n : ℝ) ^ 2 + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hsym : (symGLift G y + M).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      hMsym] using (symGLift_mem_SymG G y).1
  change (symGLift G y + M).PosDef
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun v hv => ?_⟩
  simp only [star_trivial]
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : Fin n → ℝ := ‖v‖⁻¹ • v
  have huS : u ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hnv.ne']
  have hu_le1 : ∀ i : Fin n, |u i| ≤ 1 := fun i => by
    have h1 : ‖u i‖ ≤ ‖u‖ := norm_le_pi_norm u i
    have h2 : ‖u‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using huS
    simpa [Real.norm_eq_abs, h2] using h1
  have hentry : ∀ i j : Fin n, |(symGLift G y + M - A₀) i j| < ε := by
    intro i j
    have hdiff : symGLift G y + M - A₀ = symGLift G (y - y₀) := by
      simp [A₀, map_sub]
    rw [hdiff]
    have hdist : dist y y₀ < ε := Metric.mem_ball.mp hy
    have hcoord : ∀ ij : Specified G, |y ij - y₀ ij| < ε := fun ij => by
      have hle : dist (y ij) (y₀ ij) ≤ dist y y₀ := dist_le_pi_dist y y₀ ij
      exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hle) hdist
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · by_cases hadj : G.Adj i j
      · rw [symGLift_apply_lt G (y - y₀) hlt hadj]; exact hcoord _
      · rw [symGLift_apply_nonadj G (y - y₀) (ne_of_lt hlt) hadj]; simpa using hε
    · rw [symGLift_apply_diag G (y - y₀) i]; exact hcoord _
    · by_cases hadj : G.Adj j i
      · rw [symGLift_apply_gt G (y - y₀) hgt hadj]; exact hcoord _
      · rw [symGLift_apply_nonadj G (y - y₀) (ne_of_gt hgt) (fun h => hadj ((G.adj_comm i j).mp h))]
        simpa using hε
  have hquad_u : 0 < u ⬝ᵥ ((symGLift G y + M) *ᵥ u) := by
    have hmin : δ ≤ u ⬝ᵥ (A₀ *ᵥ u) := hv₀min huS
    have hpert : |u ⬝ᵥ ((symGLift G y + M - A₀) *ᵥ u)| ≤ (n : ℝ) ^ 2 * ε := by
      have hexp : u ⬝ᵥ ((symGLift G y + M - A₀) *ᵥ u) =
          ∑ i : Fin n, ∑ j : Fin n, u i * (symGLift G y + M - A₀) i j * u j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hexp]
      calc |∑ i : Fin n, ∑ j : Fin n, u i * (symGLift G y + M - A₀) i j * u j|
          ≤ ∑ i : Fin n, |∑ j : Fin n, u i * (symGLift G y + M - A₀) i j * u j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |u i * (symGLift G y + M - A₀) i j * u j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have h1 := le_of_lt (hentry i j)
            have h2 := hu_le1 i
            have h3 := hu_le1 j
            have h12 : |u i| * |(symGLift G y + M - A₀) i j| ≤ ε := by
              nlinarith [abs_nonneg (u i), abs_nonneg ((symGLift G y + M - A₀) i j)]
            nlinarith [abs_nonneg (u j)]
        _ = (n : ℝ) ^ 2 * ε := by simp [sq]; ring
    have hsub : u ⬝ᵥ ((symGLift G y + M) *ᵥ u) =
        u ⬝ᵥ (A₀ *ᵥ u) + u ⬝ᵥ ((symGLift G y + M - A₀) *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hltδ : (n : ℝ) ^ 2 * ε < δ := by
      dsimp [ε]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [(abs_le.mp hpert).1]
  have hscale : v ⬝ᵥ ((symGLift G y + M) *ᵥ v) =
      ‖v‖ ^ 2 * (u ⬝ᵥ ((symGLift G y + M) *ᵥ u)) := by
    simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp [hnv.ne']
  rw [hscale]
  exact mul_pos (sq_pos_of_pos hnv) hquad_u

private lemma exists_posDef_matching_observed {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (G : Graph n) (X : Samples n r) (hinj : ∀ K ∈ SymG G, K * X = 0 → K = 0) :
    ∃ Sig : Square n, Sig.PosDef ∧ observed G Sig = observed G (sampleCov X) := by
  let C : Set (Specified G → ℝ) := observed G '' {Sig : Square n | Sig.PosDef}
  have hC_conv : Convex ℝ C := by
    have hpd_conv : Convex ℝ {Sig : Square n | Sig.PosDef} := by
      intro A hA B hB a b ha hb hab
      have hsym : (a • A + b • B).IsHermitian := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add, Matrix.transpose_smul]
          using congrArg₂ (fun X Y => a • X + b • Y) hA.isHermitian.eq hB.isHermitian.eq
      change (a • A + b • B).PosDef
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hsym, fun v hv => ?_⟩
      simp only [star_trivial]
      have h1 : v ⬝ᵥ ((a • A + b • B) *ᵥ v) = a * (v ⬝ᵥ (A *ᵥ v)) + b * (v ⬝ᵥ (B *ᵥ v)) := by
        simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
      rw [h1]
      have hAv : 0 < v ⬝ᵥ (A *ᵥ v) := by simpa using hA.dotProduct_mulVec_pos hv
      have hBv : 0 < v ⬝ᵥ (B *ᵥ v) := by simpa using hB.dotProduct_mulVec_pos hv
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    let obsL : Square n →ₗ[ℝ] (Specified G → ℝ) :=
      { toFun := observed G
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact hpd_conv.linear_image obsL
  have hC_open : IsOpen C := by
    have heq : C = ⋃ M ∈ {M : Square n | Mᵀ = M ∧ observed G M = 0},
        {y : Specified G → ℝ | (symGLift G y + M).PosDef} := by
      ext y
      simp only [C, Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨Sig, hSig, rfl⟩
        refine ⟨Sig - symGLift G (observed G Sig), ⟨?_, ?_⟩, ?_⟩
        · have hSigsym : Sigᵀ = Sig := by
            simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSig.isHermitian.eq
          rw [Matrix.transpose_sub, hSigsym, (symGLift_mem_SymG G _).1]
        · funext ij
          have := congrFun (observed_symGLift G (observed G Sig)) ij
          simp only [observed, Matrix.sub_apply, Pi.zero_apply] at this ⊢
          linarith
        · simpa using hSig
      · rintro ⟨M, ⟨_, hM0⟩, hpos⟩
        refine ⟨symGLift G y + M, hpos, ?_⟩
        funext ij
        have h1 := congrFun (observed_symGLift G y) ij
        have h2 := congrFun hM0 ij
        simp only [observed, Matrix.add_apply, Pi.zero_apply] at h1 h2 ⊢
        linarith
    rw [heq]
    exact isOpen_biUnion fun M hM => isOpen_posDef_affine hn G M hM.1
  by_contra hnot
  have hnotC : observed G (sampleCov X) ∉ C := fun h => hnot h
  obtain ⟨f, hfu⟩ := geometric_hahn_banach_open_point hC_conv hC_open hnotC
  let u : ℝ := f (observed G (sampleCov X))
  have huS : u ≤ f (observed G (sampleCov X)) := le_rfl
  -- Represent -f by a nonzero K ∈ SymG G via symGScale
  let vf : Specified G → ℝ := fun ij => -f (Pi.single ij 1)
  obtain ⟨K, hK, hKv⟩ := symGScale_surjective_from_SymG G vf
  have hf_eq : ∀ A : Square n, Aᵀ = A → -f (observed G A) = (A * K).trace := by
    intro A hAsym
    rw [trace_mul_eq_observed_dot_scale G hAsym hK, hKv]
    have hobs : observed G A = ∑ ij : Specified G, observed G A ij • Pi.single ij (1 : ℝ) := by
      funext ij; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hobs, map_sum]
    simp only [map_smul, smul_eq_mul, ← Finset.sum_neg_distrib, vf]
    refine Finset.sum_congr rfl fun ij _ => by ring
  have hpd_nonneg : ∀ Sig : Square n, Sig.PosDef → 0 ≤ (Sig * K).trace := by
    intro Sig hSig
    have hSigsym : Sigᵀ = Sig := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSig.isHermitian.eq
    rw [← hf_eq Sig hSigsym]
    -- Since C is a cone, f (t • observed G Sig) < u for all t > 0, so f (observed G Sig) ≤ 0
    by_contra hneg
    have hpos : 0 < f (observed G Sig) := by linarith
    let t : ℝ := max 1 ((|u| + 1) / f (observed G Sig))
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have htSig : (t • Sig).PosDef := by
      have hsym : (t • Sig).IsHermitian := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul] using
          congrArg (t • ·) hSig.isHermitian.eq
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hsym, fun v hv => ?_⟩
      simp only [star_trivial]
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        mul_pos ht (by simpa using hSig.dotProduct_mulVec_pos hv)
    have hlt := hfu (observed G (t • Sig)) ⟨t • Sig, htSig, rfl⟩
    have hobs_t : observed G (t • Sig) = t • observed G Sig := rfl
    rw [hobs_t, map_smul, smul_eq_mul] at hlt
    have hge : |u| + 1 ≤ t * f (observed G Sig) := by
      have h1 : (|u| + 1) / f (observed G Sig) ≤ t := le_max_right _ _
      exact (div_le_iff₀ hpos).mp h1
    linarith [le_abs_self u]
  have hu_nonneg : 0 ≤ u := by
    -- f (t • observed G 1) < u for all t > 0 => 0 ≤ u
    by_contra hneg
    have h1pd : (1 : Square n).PosDef := Matrix.PosDef.one
    let a := f (observed G (1 : Square n))
    let t : ℝ := if a = 0 then 1 else min 1 ((-u / 2) / |a|)
    have ht : 0 < t := by
      dsimp [t]
      split_ifs with ha
      · exact zero_lt_one
      · exact lt_min zero_lt_one (div_pos (by linarith) (abs_pos.mpr ha))
    have ht1 : (t • (1 : Square n)).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun v hv => ?_⟩
      simp only [star_trivial]
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        mul_pos ht (by simpa using h1pd.dotProduct_mulVec_pos hv)
    have hlt := hfu (observed G (t • (1 : Square n))) ⟨t • (1 : Square n), ht1, rfl⟩
    have hobs_t : observed G (t • (1 : Square n)) = t • observed G (1 : Square n) := rfl
    rw [hobs_t, map_smul, smul_eq_mul] at hlt
    change t * a < u at hlt
    dsimp [t] at hlt
    split_ifs at hlt with ha
    · rw [ha, mul_zero] at hlt; linarith
    · have habs : |min 1 (-u / 2 / |a|) * a| ≤ -u / 2 := by
        rw [abs_mul, abs_of_pos (lt_min zero_lt_one (div_pos (by linarith) (abs_pos.mpr ha)))]
        have h1 : min 1 (-u / 2 / |a|) ≤ -u / 2 / |a| := min_le_right _ _
        exact (le_div_iff₀ (abs_pos.mpr ha)).mp h1
      linarith [(abs_le.mp habs).1]
  have hS_nonpos : (sampleCov X * K).trace ≤ 0 := by
    have hSsym : (sampleCov X)ᵀ = sampleCov X := by
      simp [sampleCov, Matrix.transpose_smul, Matrix.transpose_mul]
    rw [← hf_eq (sampleCov X) hSsym]
    linarith
  -- K is PosSemidef
  have hKpsd : K.PosSemidef := by
    have hKH : K.IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hK.1
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hKH, fun v => ?_⟩
    simp only [star_trivial]
    by_contra hneg
    let α := -(v ⬝ᵥ (K *ᵥ v))
    have hα : 0 < α := by linarith
    let ε : ℝ := α / (2 * (|K.trace| + 1))
    have hε : 0 < ε := div_pos hα (by positivity)
    let Sig : Square n := Matrix.vecMulVec v v + ε • (1 : Square n)
    have hSigpd : Sig.PosDef := by
      have hsym : Sig.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        simp only [Sig, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
        congr 1; ext i j
        simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply]
        exact mul_comm _ _
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hsym, fun w hw => ?_⟩
      simp only [star_trivial]
      have h1 : w ⬝ᵥ (Sig *ᵥ w) = (v ⬝ᵥ w) ^ 2 + ε * (w ⬝ᵥ w) := by
        simp only [Sig, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
        congr 1
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      have hww : 0 < w ⬝ᵥ w := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hw
      nlinarith [sq_nonneg (v ⬝ᵥ w)]
    have htr := hpd_nonneg Sig hSigpd
    have htr_eq : (Sig * K).trace = v ⬝ᵥ (K *ᵥ v) + ε * K.trace := by
      simp only [Sig, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr_eq] at htr
    have hεtr : ε * K.trace ≤ α / 2 := by
      calc ε * K.trace ≤ ε * |K.trace| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
        _ ≤ ε * (|K.trace| + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = α / 2 := by dsimp [ε]; field_simp [show |K.trace| + 1 ≠ 0 by positivity]
    linarith
  -- From (sampleCov X * K).trace ≤ 0 and K.PosSemidef, deduce K * X = 0
  have hKX : K * X = 0 := by
    have hKH := hKpsd.isHermitian
    let Q : Square n := hKH.eigenvectorUnitary.1
    let e : Fin n → ℝ := hKH.eigenvalues
    have hspec : K = Q * Matrix.diagonal e * Qᵀ := by
      simpa [Q, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hKH.spectral_theorem
    have he_nn : ∀ i, 0 ≤ e i := hKpsd.eigenvalues_nonneg
    have htr_expr : (sampleCov X * K).trace =
        (r : ℝ)⁻¹ * ∑ i : Fin n, e i * ∑ k : Fin r, (Qᵀ * X) i k ^ 2 := by
      rw [sampleCov, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [hspec]
      calc ((X * Xᵀ) * (Q * Matrix.diagonal e * Qᵀ)).trace
          = (Qᵀ * ((X * Xᵀ) * (Q * Matrix.diagonal e))).trace := by
              rw [← Matrix.mul_assoc (X * Xᵀ) (Q * Matrix.diagonal e) Qᵀ, Matrix.trace_mul_comm]
        _ = ((Qᵀ * X) * (Qᵀ * X)ᵀ * Matrix.diagonal e).trace := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ∑ i : Fin n, e i * ∑ k : Fin r, (Qᵀ * X) i k ^ 2 := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
                Matrix.transpose_apply]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · simp only [↓reduceIte, mul_comm _ (e i)]
                congr 1
                refine Finset.sum_congr rfl fun k _ => (sq _).symm
              · intro j _ hji; simp [hji]
              · intro h; exact (h (mem_univ i)).elim
    have hsum0 : ∑ i : Fin n, e i * ∑ k : Fin r, (Qᵀ * X) i k ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ i : Fin n, e i * ∑ k : Fin r, (Qᵀ * X) i k ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (he_nn i) (Finset.sum_nonneg fun k _ => sq_nonneg _)
      have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      rw [htr_expr] at hS_nonpos
      have hle0 : ∑ i : Fin n, e i * ∑ k : Fin r, (Qᵀ * X) i k ^ 2 ≤ 0 := by
        nlinarith [inv_pos.mpr hrpos]
      exact le_antisymm hle0 hnn
    have hdiagX : Matrix.diagonal e * (Qᵀ * X) = 0 := by
      ext i k
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (he_nn j) (Finset.sum_nonneg fun l _ => sq_nonneg _)).mp hsum0 i (mem_univ i)
      simp only [Matrix.diagonal_mul, Matrix.zero_apply]
      rcases mul_eq_zero.mp hi with hei0 | hsq0
      · rw [hei0, zero_mul]
      · have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).mp hsq0 k (mem_univ k)
        rw [sq_eq_zero_iff.mp hk0, mul_zero]
    rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hdiagX, Matrix.mul_zero]
  have hK0 : K = 0 := hinj K hK hKX
  -- Contradiction: K = 0 => f = 0, impossible since f (observed G 1) < u ≤ f (observed G (sampleCov X))
  have hf0 : f = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hobs : v = ∑ ij : Specified G, v ij • Pi.single ij (1 : ℝ) := by
      funext ij; simp [Finset.sum_apply, Pi.single_apply]
    rw [hobs, map_sum]
    refine Finset.sum_eq_zero fun ij _ => ?_
    rw [map_smul]
    have h1 := congrFun hKv ij
    rw [hK0, map_zero] at h1
    have h2 : f (Pi.single ij 1) = 0 := by
      have : -f (Pi.single ij 1) = 0 := h1.symm
      linarith
    simp [h2]
  have h1pd : (1 : Square n).PosDef := Matrix.PosDef.one
  have hlt := hfu (observed G (1 : Square n)) ⟨1, h1pd, rfl⟩
  rw [hf0] at hlt
  change (0 : ℝ) < (0 : ℝ) at hlt
  exact lt_irrefl 0 hlt

private lemma hasMLE_of_exists_posDef {n r : ℕ} (hn : 0 < n) (G : Graph n) (X : Samples n r)
    (Sig : Square n) (hSig : Sig.PosDef) (hobs : observed G Sig = observed G (sampleCov X)) :
    HasMLE G X := by
  -- Step 1: On SymG G, (sampleCov X * K).trace = (Sig * K).trace
  have htr_eq : ∀ K ∈ SymG G, (sampleCov X * K).trace = (Sig * K).trace := by
    intro K hK
    have hSsym : (sampleCov X)ᵀ = sampleCov X := by
      simp [sampleCov, Matrix.transpose_smul, Matrix.transpose_mul]
    have hSigsym : Sigᵀ = Sig := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSig.isHermitian.eq
    rw [trace_mul_eq_observed_dot_scale G hSsym hK, trace_mul_eq_observed_dot_scale G hSigsym hK, hobs]
  -- Step 2: Uniform lower bound μ > 0 for Sig on unit vectors
  let μ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hSig.isHermitian.eigenvalues
  have hμ_pos : 0 < μ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      hSig.isHermitian.eigenvalues
    dsimp only [μ]; rw [hi]; exact hSig.eigenvalues_pos i
  have hSig_lb : ∀ v : Fin n → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Sig *ᵥ v) := by
    intro v
    let hH := hSig.isHermitian
    let Q : Square n := hH.eigenvectorUnitary.1
    have hspec : Sig = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
      simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
    have hQQ : Q * Qᵀ = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hH.eigenvectorUnitary
    let w : Fin n → ℝ := Qᵀ *ᵥ v
    have hvv : v ⬝ᵥ v = w ⬝ᵥ w := by
      calc v ⬝ᵥ v = v ⬝ᵥ ((Q * Qᵀ) *ᵥ v) := by rw [hQQ, Matrix.one_mulVec]
        _ = v ⬝ᵥ (Q *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
        _ = (v ᵥ* Q) ⬝ᵥ w := Matrix.dotProduct_mulVec v Q w
        _ = w ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
    have hvSigv : v ⬝ᵥ (Sig *ᵥ v) = ∑ i : Fin n, hH.eigenvalues i * (w i) ^ 2 := by
      conv_lhs => rw [hspec]
      have h1 : v ⬝ᵥ ((Q * Matrix.diagonal hH.eigenvalues * Qᵀ) *ᵥ v) =
          w ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) := by
        dsimp only [w]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hvv, hvSigv, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : μ ≤ hH.eigenvalues i := Finset.inf'_le _ (mem_univ i)
    have hsq : w i * w i = (w i) ^ 2 := (sq _).symm
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  -- Step 3: Coercivity bounds on eigenvalues of K with loss (sampleCov X) K ≤ loss (sampleCov X) 1
  let C : ℝ := loss (sampleCov X) 1
  let B : ℝ := max 1 (C - ((n : ℝ) - 1) * (1 + Real.log μ))
  let δ : ℝ := min 1 (Real.exp (-B))
  let M : ℝ := max 1 ((2 / μ) * max 1 (B - 1 - Real.log (μ / 2)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.exp_pos _)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hcoerc : ∀ K : Square n, precisionAllowed G K → loss (sampleCov X) K ≤ C →
      (∀ v : Fin n → ℝ, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v)) ∧
      (∀ i j : Fin n, |K i j| ≤ M) := by
    intro K hK hloss
    have hKsym : K ∈ SymG G :=
      ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hK.1.isHermitian.eq, hK.2⟩
    let hKH := hK.1.isHermitian
    let Q : Square n := hKH.eigenvectorUnitary.1
    let lam : Fin n → ℝ := hKH.eigenvalues
    have hlam_pos : ∀ i, 0 < lam i := hK.1.eigenvalues_pos
    have hspec : K = Q * Matrix.diagonal lam * Qᵀ := by
      simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hKH.spectral_theorem
    have hQTQ : Qᵀ * Q = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hKH.eigenvectorUnitary
    have hQQT : Q * Qᵀ = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hKH.eigenvectorUnitary
    have htr_ge : μ * ∑ i : Fin n, lam i ≤ (Sig * K).trace := by
      have htr_K : (Sig * K).trace =
          ∑ i : Fin n, lam i * ((fun a => Q a i) ⬝ᵥ (Sig *ᵥ fun a => Q a i)) := by
        rw [hspec]
        calc (Sig * (Q * Matrix.diagonal lam * Qᵀ)).trace
            = (Qᵀ * (Sig * (Q * Matrix.diagonal lam))).trace := by
                rw [← Matrix.mul_assoc Sig (Q * Matrix.diagonal lam) Qᵀ, Matrix.trace_mul_comm]
          _ = ((Qᵀ * Sig * Q) * Matrix.diagonal lam).trace := by
                simp only [Matrix.mul_assoc]
          _ = ∑ i : Fin n, (Qᵀ * Sig * Q) i i * lam i := by
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [hji]
                · intro h; exact (h (mem_univ i)).elim
          _ = ∑ i : Fin n, lam i * ((fun a => Q a i) ⬝ᵥ (Sig *ᵥ fun a => Q a i)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [mul_comm]
                congr 1
                simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
                  Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [htr_K, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcol1 : (fun a => Q a i) ⬝ᵥ (fun a => Q a i) = 1 := by
        have h := congrFun (congrFun hQTQ i) i
        simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h
      have hlb_i : μ ≤ (fun a => Q a i) ⬝ᵥ (Sig *ᵥ fun a => Q a i) := by
        simpa [hcol1] using hSig_lb (fun a => Q a i)
      rw [mul_comm μ (lam i)]
      exact mul_le_mul_of_nonneg_left hlb_i (hlam_pos i).le
    have hlog_det : Real.log K.det = ∑ i : Fin n, Real.log (lam i) := by
      rw [hKH.det_eq_prod_eigenvalues]
      exact Real.log_prod fun i _ => (hlam_pos i).ne'
    have hsum_bd : ∑ i : Fin n, (μ * lam i - Real.log (lam i)) ≤ C := by
      have h1 : loss (sampleCov X) K = (Sig * K).trace - Real.log K.det := by
        rw [loss, htr_eq K hKsym]
      rw [h1, hlog_det] at hloss
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hterm_lb : ∀ t : ℝ, 0 < t → 1 + Real.log μ ≤ μ * t - Real.log t := by
      intro t ht
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hμ_pos ht)
      rw [Real.log_mul hμ_pos.ne' ht.ne'] at h1
      linarith
    have hlam_bd : ∀ j : Fin n, δ ≤ lam j ∧ lam j ≤ M := by
      intro j
      have hrest : ((n : ℝ) - 1) * (1 + Real.log μ) ≤
          ∑ i ∈ Finset.univ.erase j, (μ * lam i - Real.log (lam i)) := by
        calc ((n : ℝ) - 1) * (1 + Real.log μ)
            = ∑ _i ∈ Finset.univ.erase j, (1 + Real.log μ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ j), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
          _ ≤ ∑ i ∈ Finset.univ.erase j, (μ * lam i - Real.log (lam i)) :=
              Finset.sum_le_sum fun i _ => hterm_lb (lam i) (hlam_pos i)
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : Fin n => μ * lam i - Real.log (lam i)) (mem_univ j)
      have hjB : μ * lam j - Real.log (lam j) ≤ B := by
        have h1 : μ * lam j - Real.log (lam j) ≤ C - ((n : ℝ) - 1) * (1 + Real.log μ) := by linarith
        exact h1.trans (le_max_right _ _)
      constructor
      · have hlog : -B ≤ Real.log (lam j) := by
          have : 0 < μ * lam j := mul_pos hμ_pos (hlam_pos j)
          linarith
        have hexp : Real.exp (-B) ≤ lam j := by
          rw [← Real.exp_log (hlam_pos j)]
          exact Real.exp_le_exp.mpr hlog
        exact (min_le_right _ _).trans hexp
      · have hhalf : Real.log ((μ / 2) * lam j) ≤ (μ / 2) * lam j - 1 :=
          Real.log_le_sub_one_of_pos (mul_pos (half_pos hμ_pos) (hlam_pos j))
        rw [Real.log_mul (half_pos hμ_pos).ne' (hlam_pos j).ne'] at hhalf
        have hle1 : (μ / 2) * lam j ≤ B - 1 - Real.log (μ / 2) := by linarith
        have hle2 : lam j ≤ (2 / μ) * max 1 (B - 1 - Real.log (μ / 2)) := by
          have hle1' : (μ / 2) * lam j ≤ max 1 (B - 1 - Real.log (μ / 2)) :=
            hle1.trans (le_max_right _ _)
          have h2μ : (2 / μ) * ((μ / 2) * lam j) = lam j := by field_simp [hμ_pos.ne']
          rw [← h2μ]
          exact mul_le_mul_of_nonneg_left hle1' (by positivity)
        exact hle2.trans (le_max_right _ _)
    constructor
    · intro v
      let w : Fin n → ℝ := Qᵀ *ᵥ v
      have hvv : v ⬝ᵥ v = w ⬝ᵥ w := by
        calc v ⬝ᵥ v = v ⬝ᵥ ((Q * Qᵀ) *ᵥ v) := by rw [hQQT, Matrix.one_mulVec]
          _ = v ⬝ᵥ (Q *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
          _ = (v ᵥ* Q) ⬝ᵥ w := Matrix.dotProduct_mulVec v Q w
          _ = w ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
      have hvKv : v ⬝ᵥ (K *ᵥ v) = ∑ i : Fin n, lam i * (w i) ^ 2 := by
        conv_lhs => rw [hspec]
        have h1 : v ⬝ᵥ ((Q * Matrix.diagonal lam * Qᵀ) *ᵥ v) = w ⬝ᵥ (Matrix.diagonal lam *ᵥ w) := by
          dsimp only [w]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        rw [h1]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hvv, hvKv, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [show w i * w i = (w i) ^ 2 from (sq _).symm]
      exact mul_le_mul_of_nonneg_right (hlam_bd i).1 (sq_nonneg _)
    · intro i j
      have hKij : K i j = ∑ k : Fin n, Q i k * lam k * Q j k := by
        rw [hspec]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [hlk]
        · intro h; exact (h (mem_univ k)).elim
      rw [hKij]
      have hrow_norm : ∀ a : Fin n, ∑ k : Fin n, Q a k ^ 2 = 1 := fun a => by
        have := congrFun (congrFun hQQT a) a
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using this
      calc |∑ k : Fin n, Q i k * lam k * Q j k|
          ≤ ∑ k : Fin n, |Q i k * lam k * Q j k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin n, M * (|Q i k| * |Q j k|) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (hlam_pos k)]
            calc |Q i k| * lam k * |Q j k| = lam k * (|Q i k| * |Q j k|) := by ring
              _ ≤ M * (|Q i k| * |Q j k|) :=
                mul_le_mul_of_nonneg_right (hlam_bd k).2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = M * ∑ k : Fin n, |Q i k| * |Q j k| := (Finset.mul_sum _ _ _).symm
        _ ≤ M * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => |Q i k|) (fun k => |Q j k|)
            simp only [sq_abs, hrow_norm, mul_one] at hcs
            have hnn : 0 ≤ ∑ k : Fin n, |Q i k| * |Q j k| :=
              Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
            nlinarith
        _ = M := mul_one M
  -- Step 4: Compact sublevel set L achieves minimum of continuous loss
  let L : Set (Square n) :=
    {K : Square n | K ∈ SymG G ∧ (∀ v : Fin n → ℝ, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v)) ∧
      (∀ i j : Fin n, |K i j| ≤ M) ∧ loss (sampleCov X) K ≤ C}
  have hL_pd : ∀ K ∈ L, precisionAllowed G K := by
    intro K ⟨hKsym, hKlb, _, _⟩
    refine ⟨?_, hKsym.2⟩
    have hKH : K.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hKsym.1
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hKH, fun v hv => ?_⟩
    simp only [star_trivial]
    have hvv : 0 < v ⬝ᵥ v := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hv
    exact lt_of_lt_of_le (mul_pos hδ_pos hvv) (hKlb v)
  have h1_mem : (1 : Square n) ∈ L := by
    refine ⟨⟨Matrix.transpose_one, fun i j hij _ => Matrix.one_apply_ne hij⟩,
      fun v => ?_, fun i j => ?_, le_rfl⟩
    · simp only [Matrix.one_mulVec]
      have h1nn : 0 ≤ v ⬝ᵥ v := by simpa using Matrix.PosSemidef.one.dotProduct_mulVec_nonneg v
      exact mul_le_of_le_one_left h1nn (min_le_left _ _)
    · by_cases hij : i = j
      · subst hij; simpa using hM_ge1
      · simp [Matrix.one_apply_ne hij]; linarith
  let box : Set (Square n) := {K : Square n | ∀ i j : Fin n, K i j ∈ Set.Icc (-M) M}
  have hbox_comp : IsCompact box := by
    have : box = Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-M) M := by
      ext K
      exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ i) j (Set.mem_univ j)⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hL_sub : L ⊆ box := fun K hK i j => abs_le.mp (hK.2.2.1 i j)
  have hcont_entry : ∀ i j : Fin n, Continuous (fun K : Square n => K i j) :=
    fun i j => (sampleEntryCLM i j).continuous
  have hL_closed : IsClosed L := by
    -- Closed intersection of: SymG G, quadratic lower bounds, box, and loss ≤ C
    let L0 : Set (Square n) :=
      {K : Square n | K ∈ SymG G ∧ (∀ v : Fin n → ℝ, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v)) ∧
        (∀ i j : Fin n, |K i j| ≤ M)}
    have hL0_closed : IsClosed L0 := by
      have h1 : IsClosed (SymG G : Set (Square n)) := by
        have : (SymG G : Set (Square n)) =
            (⋂ i : Fin n, ⋂ j : Fin n, {K : Square n | K j i = K i j}) ∩
            (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), ⋂ (_ : ¬ G.Adj i j),
              {K : Square n | K i j = 0}) := by
          ext K
          simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, SymG,
            Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk]
          constructor
          · rintro ⟨hs, hg⟩
            exact ⟨fun i j => congrFun (congrFun hs i) j, hg⟩
          · rintro ⟨hs, hg⟩
            exact ⟨by ext i j; exact hs i j, hg⟩
        rw [this]
        refine (isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_eq (hcont_entry j i) (hcont_entry i j)).inter
          (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_iInter fun _ => isClosed_eq (hcont_entry i j) continuous_const)
      have h2 : IsClosed {K : Square n | ∀ v : Fin n → ℝ, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v)} := by
        have : {K : Square n | ∀ v : Fin n → ℝ, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v)} =
            ⋂ v : Fin n → ℝ, {K : Square n | δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v)} := by
          ext K; simp
        rw [this]
        refine isClosed_iInter fun v => isClosed_le continuous_const ?_
        have hcont : Continuous (fun K : Square n => ∑ i : Fin n, ∑ j : Fin n, v i * K i j * v j) :=
          continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            (continuous_const.mul (hcont_entry i j)).mul continuous_const
        convert hcont using 1
        funext K
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h3 : IsClosed {K : Square n | ∀ i j : Fin n, |K i j| ≤ M} := by
        have : {K : Square n | ∀ i j : Fin n, |K i j| ≤ M} =
            ⋂ i : Fin n, ⋂ j : Fin n, {K : Square n | |K i j| ≤ M} := by
          ext K; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le ((hcont_entry i j).abs) continuous_const
      exact h1.inter (h2.inter h3)
    have hloss_cont : ContinuousOn (loss (sampleCov X)) L0 := by
      intro K hK
      have hKpd : K.PosDef := by
        have hKH : K.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hK.1.1
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨hKH, fun v hv => ?_⟩
        simp only [star_trivial]
        have hvv : 0 < v ⬝ᵥ v := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hv
        exact lt_of_lt_of_le (mul_pos hδ_pos hvv) (hK.2.1 v)
      have htr_cont : Continuous (fun A : Square n => (sampleCov X * A).trace) := by
        have : (fun A : Square n => (sampleCov X * A).trace) =
            fun A => ∑ i : Fin n, ∑ j : Fin n, sampleCov X i j * A j i := by
          funext A; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [this]
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hcont_entry j i)
      have hdet_cont : Continuous (fun A : Square n => A.det) :=
        Continuous.matrix_det continuous_id
      exact (htr_cont.continuousWithinAt.sub
        ((Real.continuousAt_log hKpd.det_pos.ne').comp_continuousWithinAt hdet_cont.continuousWithinAt))
    have hL_eq : L = L0 ∩ {K : Square n | loss (sampleCov X) K ≤ C} := by
      ext K; simp [L, L0, and_assoc]
    rw [hL_eq]
    exact hloss_cont.preimage_isClosed_of_isClosed hL0_closed isClosed_Iic
  have hL_comp : IsCompact L := hbox_comp.of_isClosed_subset hL_closed hL_sub
  have hloss_contL : ContinuousOn (loss (sampleCov X)) L := by
    intro K hK
    have hKpd : K.PosDef := (hL_pd K hK).1
    have htr_cont : Continuous (fun A : Square n => (sampleCov X * A).trace) := by
      have : (fun A : Square n => (sampleCov X * A).trace) =
          fun A => ∑ i : Fin n, ∑ j : Fin n, sampleCov X i j * A j i := by
        funext A; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [this]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hcont_entry j i)
    have hdet_cont : Continuous (fun A : Square n => A.det) :=
      Continuous.matrix_det continuous_id
    exact htr_cont.continuousWithinAt.sub
      ((Real.continuousAt_log hKpd.det_pos.ne').comp_continuousWithinAt hdet_cont.continuousWithinAt)
  obtain ⟨K₀, hK₀L, hK₀min⟩ := hL_comp.exists_isMinOn ⟨1, h1_mem⟩ hloss_contL
  refine ⟨K₀, hL_pd K₀ hK₀L, fun A hA => ?_⟩
  by_cases hAC : loss (sampleCov X) A ≤ C
  · obtain ⟨hAlb, hAbd⟩ := hcoerc A hA hAC
    have hAsym : A ∈ SymG G :=
      ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.isHermitian.eq, hA.2⟩
    exact hK₀min ⟨hAsym, hAlb, hAbd, hAC⟩
  · exact le_trans hK₀L.2.2.2 (le_of_not_ge hAC)

private lemma mlt_le_gcr {n : ℕ} (hn : 0 < n) (G : Graph n) :
    mlt G ≤ gcr G ∧ 0 < mlt G := by
  obtain ⟨hr_pos, _, _⟩ := gcr_mem_and_le hn G
  obtain ⟨U₀, hU₀⟩ := exists_injective_sample_of_gcr hn G
  have hae := ae_injective_sample_of_exists G U₀ hU₀
  have hmle : ∀ᵐ X ∂(volume : Measure (Vertex n → Fin (gcr G) → ℝ)), HasMLE G X := by
    filter_upwards [hae] with X hX
    obtain ⟨Sig, hSig, hobs⟩ := exists_posDef_matching_observed hn hr_pos G X hX
    exact hasMLE_of_exists_posDef hn G X Sig hSig hobs
  have hmem : gcr G ∈ {r : ℕ | 0 < r ∧
      ∀ᵐ X ∂(volume : Measure (Vertex n → Fin r → ℝ)), HasMLE G X} := ⟨hr_pos, hmle⟩
  exact ⟨Nat.sInf_le hmem, (Nat.sInf_mem ⟨gcr G, hmem⟩).1⟩

/- ============================================================================
   SECTION 5: Part 3 — gcr G = d + 2 → dep G d
   ============================================================================ -/

private lemma rank_transpose_mul_self {n r : ℕ} (Y : Samples n r) :
    (Yᵀ * Y).rank = Y.rank := by
  have hker : LinearMap.ker (Yᵀ * Y).mulVecLin = LinearMap.ker Y.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      have hdot : (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) = 0 := by
        have h1 : v ⬝ᵥ ((Yᵀ * Y) *ᵥ v) = 0 := by rw [h, dotProduct_zero]
        have h2 : v ⬝ᵥ ((Yᵀ * Y) *ᵥ v) = (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        exact h2.symm.trans h1
      funext i
      have hsq : ∑ j : Fin n, (Y *ᵥ v) j ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsq i (mem_univ i))
    · intro h
      rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Yᵀ * Y).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  rw [hker] at h1
  change (Yᵀ * Y).rank + Module.finrank ℝ (LinearMap.ker Y.mulVecLin) = _ at h1
  change Y.rank + Module.finrank ℝ (LinearMap.ker Y.mulVecLin) = _ at h2
  omega

private lemma rank_self_mul_transpose {n r : ℕ} (Y : Samples n r) :
    (Y * Yᵀ).rank = Y.rank := by
  have h1 : (Y * Yᵀ).rank = Yᵀ.rank := by
    simp [← rank_transpose_mul_self Yᵀ]
  rw [h1, Matrix.rank_transpose]

private lemma not_surj_phiMap_of_lt_gcr {n r : ℕ} (G : Graph n) (hr : 0 < r) (hlt : r < gcr G)
    (X : Samples n r) (hrank : X.rank = r) :
    ¬ Function.Surjective (fderiv ℝ (phiMap G (fun _ => 1)) X) := by
  intro hsurj
  let s1 : Fin r → ℝ := fun _ => 1
  have hstrict : HasStrictFDerivAt (phiMap G s1) (fderiv ℝ (phiMap G s1) X) X := by
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (phiMap G s1) X := (phiMap_contDiff G s1).contDiffAt
    have hfX : HasFDerivAt (phiMap G s1) (fderiv ℝ (phiMap G s1) X) X := by
      have h := phiMap_hasFDerivAt G s1 X
      rw [h.fderiv]
      exact h
    exact hcd.hasStrictFDerivAt' hfX (by simp)
  have hrange_top : (fderiv ℝ (phiMap G s1) X).range = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hmap := hstrict.map_nhds_eq_of_surj hrange_top
  let U : Set (Samples n r) := {Y : Samples n r | (Yᵀ * Y).det ≠ 0}
  have hU_open : IsOpen U := by
    have hcont_mul : Continuous (fun Y : Samples n r => Yᵀ * Y) :=
      Continuous.matrix_mul continuous_id.matrix_transpose continuous_id
    exact isOpen_ne.preimage (Continuous.matrix_det hcont_mul)
  have hX_U : X ∈ U := by
    change (Xᵀ * X).det ≠ 0
    have hrk : (Xᵀ * X).rank = r := by rw [rank_transpose_mul_self, hrank]
    have hsurj_lin : Function.Surjective (Xᵀ * X).mulVecLin := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by
        rw [Module.finrank_pi, Fintype.card_fin]; exact hrk)
    have hunit : IsUnit (Xᵀ * X) := by
      have hinj : Function.Injective (Xᵀ * X).mulVecLin :=
        LinearMap.injective_iff_surjective.mpr hsurj_lin
      have hdet : (Xᵀ * X).det ≠ 0 := by
        intro h0
        obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        exact hv0 (hinj (hv.trans (map_zero _).symm))
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hU_nhds : U ∈ 𝓝 X := hU_open.mem_nhds hX_U
  have himg_nhds : phiMap G s1 '' U ∈ 𝓝 (phiMap G s1 X) := by
    rw [← hmap]
    exact Filter.image_mem_map hU_nhds
  have himg_sub : phiMap G s1 '' U ⊆ observed G '' {M : Square n | Mᵀ = M ∧ M.rank = r} := by
    rintro _ ⟨Y, hYU, rfl⟩
    have hdiag1 : Matrix.diagonal s1 = 1 := Matrix.diagonal_one
    refine ⟨Y * Yᵀ, ⟨by simp [Matrix.transpose_mul], ?_⟩, ?_⟩
    · have hunit : IsUnit (Yᵀ * Y) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hYU)
      have hrk : (Yᵀ * Y).rank = r := by
        simpa [Fintype.card_fin] using Matrix.rank_of_isUnit (Yᵀ * Y) hunit
      rw [rank_self_mul_transpose, ← rank_transpose_mul_self, hrk]
    · simp [phiMap, hdiag1]
  have hmem_int : phiMap G s1 X ∈ interior (observed G '' {M : Square n | Mᵀ = M ∧ M.rank = r}) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset himg_nhds himg_sub)
  have hle : gcr G ≤ r := Nat.sInf_le ⟨hr, ⟨phiMap G s1 X, hmem_int⟩⟩
  omega

private lemma rank_one_concat_algIndep {n d : ℕ} (hnd : d + 1 ≤ n)
    (p : Fin n × Fin d → ℝ) (hp : AlgebraicIndependent ℚ p) :
    (Matrix.of fun (i : Fin n) (j : Fin (d + 1)) =>
      Fin.cases (motive := fun _ => ℝ) (1 : ℝ) (fun k => p (i, k)) j).rank = d + 1 := by
  classical
  let X : Samples n (d + 1) :=
    Matrix.of fun i j => Fin.cases (motive := fun _ => ℝ) (1 : ℝ) (fun k => p (i, k)) j
  -- Top (d + 1) × (d + 1) submatrix A has det ≠ 0 via algebraic independence
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j => X ⟨i.1, lt_of_lt_of_le i.2 hnd⟩ j
  let Apoly : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin n × Fin d) ℚ) :=
    Matrix.of fun i j =>
      Fin.cases (motive := fun _ => MvPolynomial (Fin n × Fin d) ℚ)
        (1 : MvPolynomial (Fin n × Fin d) ℚ)
        (fun k => MvPolynomial.X (⟨i.1, lt_of_lt_of_le i.2 hnd⟩, k)) j
  have heval_A : MvPolynomial.aeval p Apoly.det = A.det := by
    change (MvPolynomial.aeval p).toRingHom Apoly.det = A.det
    rw [RingHom.map_det (MvPolynomial.aeval p).toRingHom Apoly]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [A, X, Apoly]
    · simp [A, X, Apoly]
  -- Show coeff of Apoly.det at the identity-permutation monomial is 1 ≠ 0
  let m0 : (Fin n × Fin d) →₀ ℕ :=
    ∑ k : Fin d, Finsupp.single ((⟨k.1 + 1, by omega⟩ : Fin n), k) 1
  have hpoly_ne : Apoly.det ≠ 0 := by
    intro h0
    have hc0 : MvPolynomial.coeff m0 Apoly.det = 0 := by rw [h0, MvPolynomial.coeff_zero]
    rw [Matrix.det_apply, MvPolynomial.coeff_sum] at hc0
    have hprod_mon : ∀ (s : Finset (Fin d)) (g : Fin d → (Fin n × Fin d) →₀ ℕ),
        ∏ k ∈ s, MvPolynomial.monomial (g k) (1 : ℚ) =
          MvPolynomial.monomial (∑ k ∈ s, g k) (1 : ℚ) := by
      intro s g
      induction s using Finset.induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, mul_one]
    have hterm : ∀ σ : Equiv.Perm (Fin (d + 1)),
        MvPolynomial.coeff m0 (Equiv.Perm.sign σ • ∏ i : Fin (d + 1), Apoly (σ i) i) =
          if σ = 1 then (1 : ℚ) else 0 := by
      intro σ
      have hprod_eq : ∏ i : Fin (d + 1), Apoly (σ i) i =
          MvPolynomial.monomial
            (∑ k : Fin d, Finsupp.single ((⟨(σ k.succ).1, lt_of_lt_of_le (σ k.succ).2 hnd⟩ : Fin n), k) 1)
            (1 : ℚ) := by
        rw [Fin.prod_univ_succ]
        have h0' : Apoly (σ 0) 0 = 1 := by simp [Apoly]
        rw [h0', one_mul]
        have hX : ∀ k : Fin d, Apoly (σ k.succ) k.succ =
            MvPolynomial.monomial
              (Finsupp.single ((⟨(σ k.succ).1, lt_of_lt_of_le (σ k.succ).2 hnd⟩ : Fin n), k) 1)
              (1 : ℚ) := fun k => by
          simp [Apoly, MvPolynomial.X]
        simp_rw [hX]
        exact hprod_mon Finset.univ _
      have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin d) ℚ) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) := by simp
      rw [hprod_eq, Units.smul_def, zsmul_eq_mul, hC,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      by_cases hσ1 : σ = 1
      · subst hσ1
        have hm_eq : (∑ k : Fin d, Finsupp.single ((⟨((1 : Equiv.Perm (Fin (d + 1))) k.succ).1,
              lt_of_lt_of_le ((1 : Equiv.Perm (Fin (d + 1))) k.succ).2 hnd⟩ : Fin n), k) 1) = m0 :=
          Finset.sum_congr rfl fun _ _ => rfl
        rw [hm_eq]
        simp
      · simp only [if_neg hσ1]
        have hne_m : (∑ k : Fin d, Finsupp.single ((⟨(σ k.succ).1, lt_of_lt_of_le (σ k.succ).2 hnd⟩ : Fin n), k) 1) ≠ m0 := by
          intro heq
          apply hσ1
          have hsucc : ∀ k : Fin d, σ k.succ = k.succ := by
            intro k
            have h1 := DFunLike.congr_fun heq ((⟨(σ k.succ).1, lt_of_lt_of_le (σ k.succ).2 hnd⟩ : Fin n), k)
            simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, m0] at h1
            have hlhs : (∑ l : Fin d, if ((⟨(σ l.succ).1, lt_of_lt_of_le (σ l.succ).2 hnd⟩ : Fin n), l) =
                ((⟨(σ k.succ).1, lt_of_lt_of_le (σ k.succ).2 hnd⟩ : Fin n), k) then (1 : ℕ) else 0) = 1 := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro l _ hlk
                have : ((⟨(σ l.succ).1, lt_of_lt_of_le (σ l.succ).2 hnd⟩ : Fin n), l) ≠
                    ((⟨(σ k.succ).1, lt_of_lt_of_le (σ k.succ).2 hnd⟩ : Fin n), k) :=
                  fun h => hlk (congrArg Prod.snd h)
                simp [this]
              · intro h; exact (h (Finset.mem_univ k)).elim
            have hrhs : (∑ l : Fin d, if ((⟨l.1 + 1, by omega⟩ : Fin n), l) =
                ((⟨(σ k.succ).1, lt_of_lt_of_le (σ k.succ).2 hnd⟩ : Fin n), k) then (1 : ℕ) else 0) =
                if (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨(σ k.succ).1, lt_of_lt_of_le (σ k.succ).2 hnd⟩
                then 1 else 0 := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro l _ hlk
                have : ((⟨l.1 + 1, by omega⟩ : Fin n), l) ≠
                    ((⟨(σ k.succ).1, lt_of_lt_of_le (σ k.succ).2 hnd⟩ : Fin n), k) :=
                  fun h => hlk (congrArg Prod.snd h)
                simp [this]
              · intro h; exact (h (Finset.mem_univ k)).elim
            rw [hlhs, hrhs] at h1
            by_cases hfin : (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨(σ k.succ).1, lt_of_lt_of_le (σ k.succ).2 hnd⟩
            · exact Fin.ext (congrArg Fin.val hfin).symm
            · simp [hfin] at h1
          apply Equiv.ext
          intro i
          refine Fin.cases ?_ (fun k => by simp [hsucc k]) i
          change σ 0 = 0
          -- σ 0 must be 0 since σ maps every k.succ to k.succ
          by_contra hne0
          obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hne0
          have : σ 0 = σ k.succ := hk.symm.trans (hsucc k).symm
          exact Fin.succ_ne_zero k (σ.injective this).symm
        simp [hne_m]
    simp_rw [hterm] at hc0
    rw [Finset.sum_ite_eq' Finset.univ (1 : Equiv.Perm (Fin (d + 1)))] at hc0
    simp at hc0
  have hAdet : A.det ≠ 0 := by
    rw [← heval_A]
    intro h0
    exact hpoly_ne ((algebraicIndependent_iff_injective_aeval.mp hp) (h0.trans (map_zero _).symm))
  -- A.det ≠ 0 implies X.mulVecLin is injective, hence X.rank = d + 1
  have hinj : Function.Injective X.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hAv : A *ᵥ v = 0 := by
      funext i
      have h1 := congrFun hv ⟨i.1, lt_of_lt_of_le i.2 hnd⟩
      simpa [A, Matrix.mulVec, dotProduct] using h1
    exact Matrix.eq_zero_of_mulVec_eq_zero hAdet hAv
  have hrk := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
  change X.rank = d + 1
  exact hrk

private lemma dep_of_gcr_eq_add_two {n d : ℕ} (hn : 0 < n) (G : Graph n)
    (_hd : 2 ≤ d) (hgcr : gcr G = d + 2) :
    ∃ (p : Fin n × Fin d → ℝ) (w : Fin n → Fin n → ℝ),
      AlgebraicIndependent ℚ p ∧ (∃ i j, w i j ≠ 0) ∧
      (∀ i j, w i j = w j i) ∧ (∀ i j, ¬ G.Adj i j → w i j = 0) ∧
      ∀ i k, ∑ j, w i j * (p (j, k) - p (i, k)) = 0 := by
  classical
  have hle : d + 2 ≤ n := by
    have := (gcr_mem_and_le hn G).2.1
    omega
  obtain ⟨p, hp⟩ := exists_algebraicIndependent_prod n d
  let X : Samples n (d + 1) :=
    Matrix.of fun i j => Fin.cases (motive := fun _ => ℝ) (1 : ℝ) (fun k => p (i, k)) j
  have hXrank : X.rank = d + 1 := rank_one_concat_algIndep (by omega) p hp
  have hns : ¬ Function.Surjective (fderiv ℝ (phiMap G (fun _ => 1)) X) :=
    not_surj_phiMap_of_lt_gcr G (Nat.succ_pos d) (by omega) X hXrank
  rw [phiMap_fderiv_surjective_iff G (fun _ => 1) (fun _ => one_ne_zero) X] at hns
  have hexK : ∃ K ∈ SymG G, K * X = 0 ∧ K ≠ 0 := by
    by_contra hall
    apply hns
    intro K hK hKX
    by_contra hK0
    exact hall ⟨K, hK, hKX, hK0⟩
  obtain ⟨K, hK, hKX, hK0⟩ := hexK
  let w : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else K i j
  have hw_sym : ∀ i j, w i j = w j i := fun i j => by
    dsimp [w]
    by_cases h : i = j
    · subst h; simp
    · simp only [if_neg h, if_neg (Ne.symm h)]
      have := congrFun (congrFun hK.1 j) i
      simpa [Matrix.transpose_apply] using this
  have hw_supp : ∀ i j, ¬ G.Adj i j → w i j = 0 := fun i j hna => by
    dsimp [w]
    by_cases h : i = j
    · simp [h]
    · simp [h, hK.2 i j h hna]
  have hcol0 : ∀ i : Fin n, K i i = -(∑ j : Fin n, w i j) := by
    intro i
    have h0 := congrFun (congrFun hKX i) 0
    simp only [Matrix.mul_apply, Matrix.zero_apply, X, Matrix.of_apply, Fin.cases_zero, mul_one] at h0
    rw [← Finset.add_sum_erase Finset.univ (fun j => K i j) (mem_univ i)] at h0
    have hrest : ∑ j ∈ Finset.univ.erase i, K i j = ∑ j : Fin n, w i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => w i j) (mem_univ i)]
      simp only [w, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj => by simp [(mem_erase.mp hj).1.symm]
    rw [hrest] at h0
    linarith
  have hw_ne : ∃ i j, w i j ≠ 0 := by
    by_contra hall
    have hw0 : ∀ i j, w i j = 0 := fun i j => by
      by_contra hne; exact hall ⟨i, j, hne⟩
    apply hK0
    ext i j
    by_cases h : i = j
    · subst h
      rw [hcol0 i]
      simp [hw0]
    · have := hw0 i j
      simpa [w, h] using this
  have heq : ∀ (i : Fin n) (k : Fin d), ∑ j : Fin n, w i j * (p (j, k) - p (i, k)) = 0 := by
    intro i k
    have hk := congrFun (congrFun hKX i) k.succ
    simp only [Matrix.mul_apply, Matrix.zero_apply, X, Matrix.of_apply, Fin.cases_succ] at hk
    rw [← Finset.add_sum_erase Finset.univ (fun j => K i j * p (j, k)) (mem_univ i)] at hk
    have hrest : ∑ j ∈ Finset.univ.erase i, K i j * p (j, k) = ∑ j : Fin n, w i j * p (j, k) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => w i j * p (j, k)) (mem_univ i)]
      simp only [w, ↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j hj => by simp [(mem_erase.mp hj).1.symm]
    rw [hrest, hcol0 i] at hk
    calc ∑ j : Fin n, w i j * (p (j, k) - p (i, k))
        = (∑ j : Fin n, w i j * p (j, k)) - (∑ j : Fin n, w i j) * p (i, k) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = -(∑ j : Fin n, w i j) * p (i, k) + ∑ j : Fin n, w i j * p (j, k) := by ring
      _ = 0 := hk
  exact ⟨p, w, hp, hw_ne, hw_sym, hw_supp, heq⟩

/- ============================================================================
   SECTION 6: Part 2 — gcr G ≤ 3 → mlt G = gcr G
   ============================================================================ -/

private lemma not_hasMLE_of_psd_kernel {n r : ℕ} (G : Graph n) (X : Samples n r)
    (K : Square n) (hKsym : K ∈ SymG G) (hKpsd : K.PosSemidef) (hK0 : K ≠ 0) (hKX : K * X = 0) :
    ¬ HasMLE G X := by
  rintro ⟨K₀, _, hmin⟩
  have hKH := hKpsd.isHermitian
  let Q : Square n := hKH.eigenvectorUnitary.1
  let lam : Fin n → ℝ := hKH.eigenvalues
  have hspec : K = Q * Matrix.diagonal lam * Qᵀ := by
    simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hKH.spectral_theorem
  have hQQT : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hKH.eigenvectorUnitary
  have hQTQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hKH.eigenvectorUnitary
  have hlam_nn : ∀ i, 0 ≤ lam i := hKpsd.eigenvalues_nonneg
  have hex_pos : ∃ i₀ : Fin n, 0 < lam i₀ := by
    by_contra hall
    have hall0 : ∀ i : Fin n, lam i = 0 := fun i =>
      le_antisymm (le_of_not_gt fun hpos => hall ⟨i, hpos⟩) (hlam_nn i)
    apply hK0
    rw [hspec]
    have : Matrix.diagonal lam = 0 := by
      ext i j; by_cases h : i = j <;> simp [h, hall0]
    rw [this, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i₀, hi₀⟩ := hex_pos
  -- Choose t > 0 large enough so that loss (sampleCov X) (1 + t • K) < loss (sampleCov X) K₀
  let C : ℝ := (sampleCov X).trace - loss (sampleCov X) K₀
  let t : ℝ := max 1 (Real.exp (C + 1) / lam i₀)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A : Square n := (1 : Square n) + t • K
  have hA_allow : precisionAllowed G A := by
    refine ⟨?_, fun i j hij hna => ?_⟩
    · have hsym : A.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        simp only [A, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hKsym.1]
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hsym, fun v hv => ?_⟩
      simp only [star_trivial]
      have h1 : v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v + t * (v ⬝ᵥ (K *ᵥ v)) := by
        simp [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [h1]
      have hvv : 0 < v ⬝ᵥ v := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hv
      have hvKv : 0 ≤ v ⬝ᵥ (K *ᵥ v) := by simpa using hKpsd.dotProduct_mulVec_nonneg v
      nlinarith
    · simp [A, Matrix.one_apply_ne hij, hKsym.2 i j hij hna]
  have htr_A : (sampleCov X * A).trace = (sampleCov X).trace := by
    have hSK : sampleCov X * K = 0 := by
      have hXTK : Xᵀ * K = 0 := by
        have := congrArg Matrix.transpose hKX
        simpa [Matrix.transpose_mul, hKsym.1] using this
      rw [sampleCov, Matrix.smul_mul, Matrix.mul_assoc, hXTK, Matrix.mul_zero, smul_zero]
    simp [A, Matrix.mul_add, hSK]
  have hdet_A : A.det = ∏ i : Fin n, (1 + t * lam i) := by
    have hAeq : A = Q * Matrix.diagonal (fun i => 1 + t * lam i) * Qᵀ := by
      have h1 : (1 : Square n) = Q * (1 : Square n) * Qᵀ := by rw [Matrix.mul_one, hQQT]
      have hdiag : (1 : Square n) + t • Matrix.diagonal lam =
          Matrix.diagonal (fun i => 1 + t * lam i) := by
        ext i j; by_cases h : i = j <;> simp [h]
      calc A = Q * 1 * Qᵀ + t • (Q * Matrix.diagonal lam * Qᵀ) := by rw [← h1, ← hspec]
        _ = Q * (1 + t • Matrix.diagonal lam) * Qᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = Q * Matrix.diagonal (fun i => 1 + t * lam i) * Qᵀ := by rw [hdiag]
    rw [hAeq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQQT,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hdet_lb : Real.exp (C + 1) < A.det := by
    rw [hdet_A]
    have hprod_ge : 1 + t * lam i₀ ≤ ∏ i : Fin n, (1 + t * lam i) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 + t * lam i) (Finset.mem_univ i₀)]
      have hge1 : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (1 + t * lam i) :=
        Finset.one_le_prod fun i _ => by linarith [mul_nonneg ht.le (hlam_nn i)]
      have hpos0 : 0 ≤ 1 + t * lam i₀ := by linarith [mul_pos ht hi₀]
      nlinarith
    have ht_ge : Real.exp (C + 1) ≤ t * lam i₀ := by
      have h1 : Real.exp (C + 1) / lam i₀ ≤ t := le_max_right _ _
      exact (div_le_iff₀ hi₀).mp h1
    linarith
  have hlog_gt : C + 1 < Real.log A.det := by
    rw [← Real.log_exp (C + 1)]
    exact Real.log_lt_log (Real.exp_pos _) hdet_lb
  have hle := hmin A hA_allow
  rw [loss, loss, htr_A] at hle
  dsimp only [C] at hlog_gt
  rw [loss] at hlog_gt
  linarith

private lemma exists_edge_of_two_le_gcr {n : ℕ} (hn : 0 < n) (G : Graph n) (h2 : 2 ≤ gcr G) :
    ∃ u v : Fin n, G.Adj u v := by
  by_contra hall
  have hno : ∀ u v : Fin n, ¬ G.Adj u v := fun u v hadj => hall ⟨u, v, hadj⟩
  let X : Samples n 1 := Matrix.of fun _ _ => 1
  have hXrank : X.rank = 1 := by
    have h1 : (Xᵀ * X) = Matrix.of fun (_ _ : Fin 1) => (n : ℝ) := by
      ext a b
      simp [X, Matrix.mul_apply]
    have hdet : (Xᵀ * X).det ≠ 0 := by
      rw [h1, Matrix.det_fin_one]
      exact Nat.cast_ne_zero.mpr hn.ne'
    have hunit : IsUnit (Xᵀ * X) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    rw [← rank_transpose_mul_self]
    simpa [Fintype.card_fin] using Matrix.rank_of_isUnit (Xᵀ * X) hunit
  have hns : ¬ Function.Surjective (fderiv ℝ (phiMap G (fun _ => 1)) X) :=
    not_surj_phiMap_of_lt_gcr G zero_lt_one (by omega) X hXrank
  rw [phiMap_fderiv_surjective_iff G (fun _ => 1) (fun _ => one_ne_zero) X] at hns
  apply hns
  intro K hK hKX
  ext i j
  by_cases hij : i = j
  · subst hij
    have h0 := congrFun (congrFun hKX i) 0
    simp only [Matrix.mul_apply, Matrix.zero_apply, X, Matrix.of_apply, mul_one] at h0
    rw [Finset.sum_eq_single i] at h0
    · exact h0
    · intro k _ hki; exact hK.2 i k hki.symm (hno i k)
    · intro h; exact (h (Finset.mem_univ i)).elim
  · exact hK.2 i j hij (hno i j)

private lemma not_mem_mltSet_one_of_adj {n : ℕ} (G : Graph n) {u v : Fin n} (huv : G.Adj u v) :
    ¬ (∀ᵐ X ∂(volume : Measure (Vertex n → Fin 1 → ℝ)), HasMLE G X) := by
  intro hae
  have hne : u ≠ v := G.ne_of_adj huv
  let Ω : Set (Vertex n → Fin 1 → ℝ) := {X | 0 < X u 0}
  have hΩ_open : IsOpen Ω :=
    isOpen_lt continuous_const ((continuous_apply (0 : Fin 1)).comp (continuous_apply u))
  have hΩ_ne : Ω.Nonempty := ⟨fun _ _ => 1, show (0 : ℝ) < 1 from zero_lt_one⟩
  have hΩ_pos : (0 : ENNReal) < volume Ω := hΩ_open.measure_pos volume hΩ_ne
  have hsub : Ω ⊆ {X : Vertex n → Fin 1 → ℝ | ¬ HasMLE G X} := by
    intro X hX
    let c : Fin n → ℝ := fun i => if i = u then X v 0 else if i = v then -(X u 0) else 0
    let K : Square n := Matrix.vecMulVec c c
    have hKsym : K ∈ SymG G := by
      refine ⟨by ext i j; simp [K, Matrix.vecMulVec_apply, mul_comm], fun i j hij hna => ?_⟩
      simp only [K, Matrix.vecMulVec_apply, c]
      by_cases hiu : i = u
      · subst hiu
        have hjv : j ≠ v := fun h => hna (h ▸ huv)
        simp [hij.symm, hjv]
      · by_cases hiv : i = v
        · subst hiv
          have hju : j ≠ u := fun h => hna (h ▸ (G.adj_comm u i).mp huv)
          simp [hju, hij.symm]
        · simp [hiu, hiv]
    have hKpsd : K.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hKsym.1,
        fun w => ?_⟩
      simp only [star_trivial]
      have h1 : w ⬝ᵥ (K *ᵥ w) = (c ⬝ᵥ w) ^ 2 := by
        simp only [K, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]; exact sq_nonneg _
    have hK0 : K ≠ 0 := by
      intro h0
      have hvv := congrFun (congrFun h0 v) v
      simp only [K, Matrix.vecMulVec_apply, Matrix.zero_apply, c, if_neg hne.symm, ↓reduceIte] at hvv
      have hpos : 0 < X u 0 := hX
      nlinarith
    have hKX : K * (Matrix.of X) = 0 := by
      ext i k
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      simp only [K, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Matrix.of_apply]
      have hsum : ∑ j : Fin n, c j * X j 0 = 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => c j * X j 0) (Finset.mem_univ u)]
        have hv_er : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase _ _ hv_er]
        have hrest : ∑ j ∈ (Finset.univ.erase u).erase v, c j * X j 0 = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
            have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [c, hju, hjv]
        rw [hrest, add_zero]
        simp only [c, ↓reduceIte, if_neg hne.symm]
        ring
      calc ∑ j : Fin n, c i * c j * X j 0
          = c i * ∑ j : Fin n, c j * X j 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hsum, mul_zero]
    exact not_hasMLE_of_psd_kernel G (Matrix.of X) K hKsym hKpsd hK0 hKX
  have hzero : volume Ω = 0 := measure_mono_null hsub (MeasureTheory.ae_iff.mp hae)
  exact hΩ_pos.ne' hzero

private lemma exists_cycle_or_leaf {n : ℕ} (H : Graph n) (hedge : ∃ u v : Fin n, H.Adj u v) :
    (∃ (k : ℕ) (v : Fin k → Fin n), 3 ≤ k ∧ Function.Injective v ∧
      ∀ i : Fin k, H.Adj (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩)) ∨
    (∃ a b : Fin n, H.Adj a b ∧ ∀ c : Fin n, H.Adj a c → c = b) := by
  classical
  -- Maximize length of a Nodup H-chain of vertices
  let Valid (l : List (Fin n)) : Prop := l.Nodup ∧ l.IsChain H.Adj
  have hlen_le : ∀ l : List (Fin n), Valid l → l.length ≤ n := fun l hl => by
    have h1 := List.Nodup.length_le_card hl.1
    simpa [Fintype.card_fin] using h1
  let lens : Finset ℕ := (Finset.range (n + 1)).filter fun m => ∃ l : List (Fin n), Valid l ∧ l.length = m
  obtain ⟨u₀, v₀, huv₀⟩ := hedge
  have h2_mem : 2 ∈ lens := by
    have hne : u₀ ≠ v₀ := H.ne_of_adj huv₀
    have h2le : 2 ≤ n := by
      have hcard : ({u₀, v₀} : Finset (Fin n)).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ ({u₀, v₀} : Finset (Fin n))
      rw [Finset.card_pair hne] at hcard
      exact hcard
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), [u₀, v₀], ?_, rfl⟩
    exact ⟨by simp [hne], by simp [huv₀]⟩
  let L := lens.max' ⟨2, h2_mem⟩
  have hL_ge2 : 2 ≤ L := Finset.le_max' lens 2 h2_mem
  obtain ⟨l, ⟨hl_nodup, hl_chain⟩, hl_len⟩ := (Finset.mem_filter.mp (Finset.max'_mem lens ⟨2, h2_mem⟩)).2
  have hL_max : ∀ l' : List (Fin n), Valid l' → l'.length ≤ L := fun l' hl' => by
    have hm : l'.length ∈ lens :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le l' hl')), l', hl', rfl⟩
    exact Finset.le_max' lens l'.length hm
  have hget_adj : ∀ (i : ℕ) (hi : i + 1 < l.length),
      H.Adj l[i] l[i + 1] := by
    intro i hi
    exact List.isChain_iff_getElem.mp hl_chain i hi
  let a : Fin n := l[L - 1]'(by omega)
  let b : Fin n := l[L - 2]'(by omega)
  have hab : H.Adj a b := by
    have h1 := hget_adj (L - 2) (by omega)
    have hidx : L - 2 + 1 = L - 1 := by omega
    exact (H.adj_comm b a).mp (by simpa [a, b, hidx] using h1)
  by_cases hother : ∃ c : Fin n, H.Adj a c ∧ c ≠ b
  · left
    obtain ⟨c, hac, hcb⟩ := hother
    have hcmem : c ∈ l := by
      by_contra hnot
      have hl'_nd : (l ++ [c]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hl_nodup, List.nodup_singleton c, fun x hx y hy => by
          rw [List.mem_singleton.mp hy]; exact fun heq => hnot (heq ▸ hx)⟩
      have hl'_ch : (l ++ [c]).IsChain H.Adj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < l.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hget_adj i hlt
        · have hi_eq : i = l.length - 1 := by omega
          have h1 : (l ++ [c])[i] = a := by
            rw [List.getElem_append_left (by omega)]
            congr 1; omega
          have h2 : (l ++ [c])[i + 1] = c := by
            rw [List.getElem_append_right (by omega)]
            have : i + 1 - l.length = 0 := by omega
            simp [this]
          rw [h1, h2]; exact hac
      have hle := hL_max (l ++ [c]) ⟨hl'_nd, hl'_ch⟩
      rw [List.length_append, List.length_singleton, hl_len] at hle
      omega
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hcmem
    have hidx_ne_last : idx ≠ L - 1 := by
      intro heq
      have hca : c = a := by
        rw [← hidx_eq]; dsimp [a]; congr 1
      exact H.loopless.irrefl a (hca ▸ hac)
    have hidx_ne_prev : idx ≠ L - 2 := by
      intro heq
      apply hcb
      rw [← hidx_eq]; dsimp [b]; congr 1
    have hk_ge3 : 3 ≤ L - idx := by omega
    let k := L - idx
    let cyc : Fin k → Fin n := fun i => l[idx + i.1]'(by omega)
    refine ⟨k, cyc, hk_ge3, ?_, ?_⟩
    · intro i₁ i₂ heq
      have h1 := (List.Nodup.getElem_inj_iff hl_nodup).mp heq
      exact Fin.ext (by omega)
    · intro i
      by_cases hlast : i.1 + 1 < k
      · have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hlast
        have hstep := hget_adj (idx + i.1) (by omega)
        have hsub : cyc ⟨(i.1 + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩ = l[idx + i.1 + 1]'(by omega) := by
          dsimp [cyc]; congr 1; omega
        rw [hsub]
        exact hstep
      · have hi_eq : i.1 = k - 1 := by omega
        have hmod : (i.1 + 1) % k = 0 := by
          rw [hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hv1 : cyc i = a := by
          dsimp [cyc, a]; congr 1; omega
        have hv2 : cyc ⟨(i.1 + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩ = c := by
          dsimp [cyc]
          have hix : idx + (i.1 + 1) % k = idx := by omega
          simpa [hix] using hidx_eq
        rw [hv1, hv2]; exact hac
  · right
    refine ⟨a, b, hab, fun c hac => ?_⟩
    by_contra hcb
    exact hother ⟨c, hac, hcb⟩

private lemma exists_cycle_of_three_le_gcr {n : ℕ} (hn : 0 < n) (G : Graph n) (h3 : 3 ≤ gcr G) :
    ∃ (k : ℕ) (v : Fin k → Fin n), 3 ≤ k ∧ Function.Injective v ∧
      ∀ i : Fin k, G.Adj (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩) := by
  by_contra hnocyc
  have hn2 : 2 ≤ n := by
    have := (gcr_mem_and_le hn G).2.1
    omega
  let X : Samples n 2 := Matrix.of fun i j => Fin.cases (motive := fun _ => ℝ) (1 : ℝ) (fun _ => (i.1 : ℝ)) j
  have hXrank : X.rank = 2 := by
    -- Top 2 × 2 submatrix has det = 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => X ⟨i.1, by omega⟩ j
    have hAdet : A.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      have h00 : A 0 0 = 1 := rfl
      have h01 : A 0 1 = 0 := by
        change Fin.cases (motive := fun _ => ℝ) (1 : ℝ) (fun _ => ((0 : ℕ) : ℝ)) (Fin.succ (0 : Fin 1)) = 0
        rw [Fin.cases_succ]
        norm_num
      have h10 : A 1 0 = 1 := rfl
      have h11 : A 1 1 = 1 := by
        change Fin.cases (motive := fun _ => ℝ) (1 : ℝ) (fun _ => ((1 : ℕ) : ℝ)) (Fin.succ (0 : Fin 1)) = 1
        rw [Fin.cases_succ]
        norm_num
      rw [h00, h01, h10, h11]
      norm_num
    have hinj : Function.Injective X.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hAv : A *ᵥ v = 0 := by
        funext i
        have := congrFun hv ⟨i.1, by omega⟩
        simpa [A, Matrix.mulVec, dotProduct] using this
      exact Matrix.eq_zero_of_mulVec_eq_zero hAdet hAv
    have hrk := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
    exact hrk
  have hns : ¬ Function.Surjective (fderiv ℝ (phiMap G (fun _ => 1)) X) :=
    not_surj_phiMap_of_lt_gcr G (by decide) (by omega) X hXrank
  rw [phiMap_fderiv_surjective_iff G (fun _ => 1) (fun _ => one_ne_zero) X] at hns
  apply hns
  intro K hK hKX
  -- Define subgraph H of edges where K i j ≠ 0
  let H : Graph n :=
    { Adj := fun i j => i ≠ j ∧ K i j ≠ 0
      symm := ⟨fun i j ⟨hne, hval⟩ => ⟨hne.symm, by
        have hsym_ij := congrFun (congrFun hK.1 i) j
        rw [Matrix.transpose_apply] at hsym_ij
        rw [hsym_ij]
        exact hval⟩⟩
      loopless := ⟨fun i ⟨h, _⟩ => h rfl⟩ }
  have hHsub : ∀ u v : Fin n, H.Adj u v → G.Adj u v := fun u v ⟨hne, hval⟩ => by
    by_contra hna; exact hval (hK.2 u v hne hna)
  have hno_off : ∀ i j : Fin n, i ≠ j → K i j = 0 := by
    intro i j hij
    by_contra hval
    rcases exists_cycle_or_leaf H ⟨i, j, hij, hval⟩ with ⟨k, v, hk3, hv_inj, hv_adj⟩ | ⟨a, b, hab, huniq⟩
    · exact hnocyc ⟨k, v, hk3, hv_inj, fun t => hHsub _ _ (hv_adj t)⟩
    · -- Leaf a with unique H-neighbor b: row a of K * X = 0 forces K a b = 0
      have h0 := congrFun (congrFun hKX a) 0
      have h1 := congrFun (congrFun hKX a) 1
      have hsucc : (1 : Fin 2) = Fin.succ 0 := rfl
      simp only [Matrix.mul_apply, Matrix.zero_apply, X, Matrix.of_apply, Fin.cases_zero,
        hsucc, Fin.cases_succ, mul_one] at h0 h1
      have hrest0 : ∀ c : Fin n, c ≠ a → c ≠ b → K a c = 0 := fun c hca hcb => by
        by_contra hne
        exact hcb (huniq c ⟨hca.symm, hne⟩)
      have hsum0 : ∑ c : Fin n, K a c = K a a + K a b := by
        rw [← Finset.add_sum_erase Finset.univ (fun c => K a c) (Finset.mem_univ a)]
        have hb_er : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.1.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_er]
        have hr : ∑ c ∈ (Finset.univ.erase a).erase b, K a c = 0 :=
          Finset.sum_eq_zero fun c hc => hrest0 c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            (Finset.mem_erase.mp hc).1
        rw [hr, add_zero]
      have hsum1 : ∑ c : Fin n, K a c * (c.1 : ℝ) = K a a * (a.1 : ℝ) + K a b * (b.1 : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun c => K a c * (c.1 : ℝ)) (Finset.mem_univ a)]
        have hb_er : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.1.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_er]
        have hr : ∑ c ∈ (Finset.univ.erase a).erase b, K a c * (c.1 : ℝ) = 0 :=
          Finset.sum_eq_zero fun c hc => by
            rw [hrest0 c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
              (Finset.mem_erase.mp hc).1, zero_mul]
        rw [hr, add_zero]
      rw [hsum0] at h0
      rw [hsum1] at h1
      have hdiff : K a b * ((b.1 : ℝ) - (a.1 : ℝ)) = 0 := by linear_combination h1 - (a.1 : ℝ) * h0
      have hba : (b.1 : ℝ) - (a.1 : ℝ) ≠ 0 := by
        intro heq
        apply hab.1
        have : (b.1 : ℝ) = (a.1 : ℝ) := sub_eq_zero.mp heq
        exact Fin.ext (Nat.cast_injective this).symm
      exact hab.2 ((mul_eq_zero.mp hdiff).resolve_right hba)
  ext i j
  by_cases hij : i = j
  · subst hij
    have h0 := congrFun (congrFun hKX i) 0
    simp only [Matrix.mul_apply, Matrix.zero_apply, X, Matrix.of_apply, Fin.cases_zero, mul_one] at h0
    rw [Finset.sum_eq_single i] at h0
    · exact h0
    · intro c _ hci; exact hno_off i c hci.symm
    · intro h; exact (h (Finset.mem_univ i)).elim
  · exact hno_off i j hij

private lemma not_hasMLE_of_cycle_cone {n k : ℕ} (G : Graph n) (hk : 3 ≤ k)
    (v : Fin k → Fin n) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, G.Adj (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩))
    (X : Vertex n → Fin 2 → ℝ)
    (hXpos : ∀ a : Fin k, 0 < X (v a) 0)
    (hXslope : ∀ a : Fin (k - 1),
      X (v ⟨a.1, by omega⟩) 1 * X (v ⟨a.1 + 1, by omega⟩) 0 <
        X (v ⟨a.1 + 1, by omega⟩) 1 * X (v ⟨a.1, by omega⟩) 0) :
    ¬ HasMLE G (Matrix.of X) := by
  let r : Fin k → ℝ := fun a => X (v a) 0
  let t : Fin k → ℝ := fun a => X (v a) 1 / r a
  have hr_pos : ∀ a : Fin k, 0 < r a := hXpos
  have ht_lt : ∀ a : Fin (k - 1), t ⟨a.1, by omega⟩ < t ⟨a.1 + 1, by omega⟩ := by
    intro a
    dsimp [t, r]
    rw [div_lt_div_iff₀ (hr_pos ⟨a.1, by omega⟩) (hr_pos ⟨a.1 + 1, by omega⟩)]
    exact hXslope a
  have hd_pos : ∀ a : Fin (k - 1), 0 < t ⟨a.1 + 1, by omega⟩ - t ⟨a.1, by omega⟩ :=
    fun a => sub_pos.mpr (ht_lt a)
  have htele : ∀ f : Fin k → ℝ,
      ∑ a : Fin (k - 1), (f ⟨a.1 + 1, by omega⟩ - f ⟨a.1, by omega⟩) =
        f ⟨k - 1, by omega⟩ - f ⟨0, by omega⟩ := by
    intro f
    have hstep : ∀ (m : ℕ) (hm : m < k),
        ∑ a : Fin m, (f ⟨a.1 + 1, by omega⟩ - f ⟨a.1, by omega⟩) =
          f ⟨m, hm⟩ - f ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        ring
    exact hstep (k - 1) (by omega)
  have hD_eq : ∑ a : Fin (k - 1), (t ⟨a.1 + 1, by omega⟩ - t ⟨a.1, by omega⟩) =
      t ⟨k - 1, by omega⟩ - t ⟨0, by omega⟩ := htele t
  have hD_pos : 0 < t ⟨k - 1, by omega⟩ - t ⟨0, by omega⟩ := by
    rw [← hD_eq]
    exact Finset.sum_pos (fun a _ => hd_pos a)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  let e_a : Fin (k - 1) → (Fin n → ℝ) := fun a i =>
    if i = v ⟨a.1, by omega⟩ then -(r ⟨a.1, by omega⟩)⁻¹
    else if i = v ⟨a.1 + 1, by omega⟩ then (r ⟨a.1 + 1, by omega⟩)⁻¹
    else 0
  let e_close : Fin n → ℝ := fun i =>
    if i = v ⟨0, by omega⟩ then -(r ⟨0, by omega⟩)⁻¹
    else if i = v ⟨k - 1, by omega⟩ then (r ⟨k - 1, by omega⟩)⁻¹
    else 0
  let d_a : Fin (k - 1) → ℝ := fun a => t ⟨a.1 + 1, by omega⟩ - t ⟨a.1, by omega⟩
  let D : ℝ := t ⟨k - 1, by omega⟩ - t ⟨0, by omega⟩
  let K : Square n :=
    (∑ a : Fin (k - 1), (d_a a)⁻¹ • Matrix.vecMulVec (e_a a) (e_a a)) -
      D⁻¹ • Matrix.vecMulVec e_close e_close
  have hdot_ea : ∀ (a : Fin (k - 1)) (w : Fin n → ℝ),
      e_a a ⬝ᵥ w = w (v ⟨a.1 + 1, by omega⟩) / r ⟨a.1 + 1, by omega⟩ -
        w (v ⟨a.1, by omega⟩) / r ⟨a.1, by omega⟩ := by
    intro a w
    have hne_v : v ⟨a.1, by omega⟩ ≠ v ⟨a.1 + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
    simp only [dotProduct]
    rw [← Finset.add_sum_erase Finset.univ (fun i => e_a a i * w i) (mem_univ (v ⟨a.1, by omega⟩))]
    have hmem2 : v ⟨a.1 + 1, by omega⟩ ∈ Finset.univ.erase (v ⟨a.1, by omega⟩) :=
      mem_erase.mpr ⟨hne_v.symm, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ i ∈ (Finset.univ.erase (v ⟨a.1, by omega⟩)).erase (v ⟨a.1 + 1, by omega⟩),
        e_a a i * w i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h1 : i ≠ v ⟨a.1 + 1, by omega⟩ := (mem_erase.mp hi).1
        have h2 : i ≠ v ⟨a.1, by omega⟩ := (mem_erase.mp (mem_erase.mp hi).2).1
        simp [e_a, h1, h2]
    rw [hrest, add_zero]
    simp only [e_a, ↓reduceIte, if_neg hne_v.symm]
    ring
  have hdot_ec : ∀ w : Fin n → ℝ,
      e_close ⬝ᵥ w = w (v ⟨k - 1, by omega⟩) / r ⟨k - 1, by omega⟩ -
        w (v ⟨0, by omega⟩) / r ⟨0, by omega⟩ := by
    intro w
    have hne_v : v ⟨0, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
    simp only [dotProduct]
    rw [← Finset.add_sum_erase Finset.univ (fun i => e_close i * w i) (mem_univ (v ⟨0, by omega⟩))]
    have hmem2 : v ⟨k - 1, by omega⟩ ∈ Finset.univ.erase (v ⟨0, by omega⟩) :=
      mem_erase.mpr ⟨hne_v.symm, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ i ∈ (Finset.univ.erase (v ⟨0, by omega⟩)).erase (v ⟨k - 1, by omega⟩),
        e_close i * w i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h1 : i ≠ v ⟨k - 1, by omega⟩ := (mem_erase.mp hi).1
        have h2 : i ≠ v ⟨0, by omega⟩ := (mem_erase.mp (mem_erase.mp hi).2).1
        simp [e_close, h1, h2]
    rw [hrest, add_zero]
    simp only [e_close, ↓reduceIte, if_neg hne_v.symm]
    ring
  have hKsym : K ∈ SymG G := by
    constructor
    · simp only [K, Matrix.transpose_sub, Matrix.transpose_sum, Matrix.transpose_smul]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        congr 1; ext i j
        simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply]
        exact mul_comm _ _
      · congr 1; ext i j
        simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply]
        exact mul_comm _ _
    · intro i j hij hna
      simp only [K, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply]
      have hterm0 : ∀ a : Fin (k - 1), e_a a i * e_a a j = 0 := by
        intro a
        have hadj_a : G.Adj (v ⟨a.1, by omega⟩) (v ⟨a.1 + 1, by omega⟩) := by
          have h := hv_adj ⟨a.1, by omega⟩
          have hmod : (a.1 + 1) % k = a.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hmod] using h
        dsimp [e_a]
        by_cases hi1 : i = v ⟨a.1, by omega⟩
        · subst hi1
          have hj2 : j ≠ v ⟨a.1 + 1, by omega⟩ := fun h => hna (h ▸ hadj_a)
          simp [hij.symm, hj2]
        · by_cases hi2 : i = v ⟨a.1 + 1, by omega⟩
          · subst hi2
            have hj1 : j ≠ v ⟨a.1, by omega⟩ := fun h => hna (h ▸ (G.adj_comm _ _).mp hadj_a)
            simp [hj1, hij.symm]
          · simp [hi1, hi2]
      have hclose0 : e_close i * e_close j = 0 := by
        have hadj_c : G.Adj (v ⟨k - 1, by omega⟩) (v ⟨0, by omega⟩) := by
          have h := hv_adj ⟨k - 1, by omega⟩
          have hmod : (k - 1 + 1) % k = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simpa [hmod] using h
        dsimp [e_close]
        by_cases hi1 : i = v ⟨0, by omega⟩
        · subst hi1
          have hj2 : j ≠ v ⟨k - 1, by omega⟩ := fun h => hna (h ▸ (G.adj_comm _ _).mp hadj_c)
          simp [hij.symm, hj2]
        · by_cases hi2 : i = v ⟨k - 1, by omega⟩
          · subst hi2
            have hj1 : j ≠ v ⟨0, by omega⟩ := fun h => hna (h ▸ hadj_c)
            simp [hj1, hij.symm]
          · simp [hi1, hi2]
      simp [hterm0, hclose0]
  have hKpsd : K.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hKsym.1, fun w => ?_⟩
    simp only [star_trivial]
    have hvec_quad : ∀ (e : Fin n → ℝ), w ⬝ᵥ (Matrix.vecMulVec e e *ᵥ w) = (e ⬝ᵥ w) ^ 2 := by
      intro e
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hquad : w ⬝ᵥ (K *ᵥ w) =
        (∑ a : Fin (k - 1), (d_a a)⁻¹ * (e_a a ⬝ᵥ w) ^ 2) - D⁻¹ * (e_close ⬝ᵥ w) ^ 2 := by
      simp only [K, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, hvec_quad]
    rw [hquad]
    let u : Fin k → ℝ := fun a => w (v a) / r a
    have hea_u : ∀ a : Fin (k - 1), e_a a ⬝ᵥ w = u ⟨a.1 + 1, by omega⟩ - u ⟨a.1, by omega⟩ :=
      fun a => hdot_ea a w
    have hec_u : e_close ⬝ᵥ w = ∑ a : Fin (k - 1), (e_a a ⬝ᵥ w) := by
      simp_rw [hea_u]
      rw [htele u]
      exact hdot_ec w
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k - 1)))
      (fun a => Real.sqrt (d_a a))
      (fun a => (e_a a ⬝ᵥ w) / Real.sqrt (d_a a))
    have hlhs_cs : ∑ a : Fin (k - 1), Real.sqrt (d_a a) * ((e_a a ⬝ᵥ w) / Real.sqrt (d_a a)) =
        e_close ⬝ᵥ w := by
      rw [hec_u]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq : Real.sqrt (d_a a) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos a)).ne'
      field_simp [hsq]
    have hrhs1 : ∑ a : Fin (k - 1), Real.sqrt (d_a a) ^ 2 = D := by
      dsimp only [D]
      rw [← hD_eq]
      refine Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hd_pos a).le
    have hrhs2 : ∑ a : Fin (k - 1), ((e_a a ⬝ᵥ w) / Real.sqrt (d_a a)) ^ 2 =
        ∑ a : Fin (k - 1), (d_a a)⁻¹ * (e_a a ⬝ᵥ w) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [div_pow, Real.sq_sqrt (hd_pos a).le, div_eq_inv_mul]
    rw [hlhs_cs, hrhs1, hrhs2] at hcs
    have hdiv := (div_le_iff₀' hD_pos).mpr hcs
    rw [div_eq_inv_mul] at hdiv
    linarith
  have hK0 : K ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 (v ⟨0, by omega⟩)) (v ⟨1, by omega⟩)
    simp only [K, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Matrix.zero_apply] at h01
    have hv01 : v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
    have hv1k : v ⟨1, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
    have hcl : e_close (v ⟨1, by omega⟩) = 0 := by
      simp [e_close, hv01.symm, hv1k]
    have hsum_only0 : ∑ a : Fin (k - 1), (d_a a)⁻¹ * (e_a a (v ⟨0, by omega⟩) * e_a a (v ⟨1, by omega⟩)) =
        (d_a ⟨0, by omega⟩)⁻¹ * (-(r ⟨0, by omega⟩)⁻¹ * (r ⟨1, by omega⟩)⁻¹) := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [e_a, hv01.symm]
      · intro a _ ha
        have ha0 : a.1 ≠ 0 := fun h => ha (Fin.ext h)
        have hne0a : v ⟨0, by omega⟩ ≠ v ⟨a.1, by omega⟩ := fun h => by
          have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
        have hne0a1 : v ⟨0, by omega⟩ ≠ v ⟨a.1 + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
        simp [e_a, hne0a, hne0a1]
      · intro h; exact (h (mem_univ _)).elim
    rw [hsum_only0, hcl, mul_zero, mul_zero, sub_zero] at h01
    have hpos_prod : (d_a ⟨0, by omega⟩)⁻¹ * ((r ⟨0, by omega⟩)⁻¹ * (r ⟨1, by omega⟩)⁻¹) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hd_pos ⟨0, by omega⟩).ne')
        (mul_ne_zero (inv_ne_zero (hr_pos ⟨0, by omega⟩).ne')
          (inv_ne_zero (hr_pos ⟨1, by omega⟩).ne'))
    apply hpos_prod
    linarith
  have hKX : K * (Matrix.of X) = 0 := by
    ext i j
    have hcol_eq : (K * (Matrix.of X)) i j =
        (∑ a : Fin (k - 1), (d_a a)⁻¹ * e_a a i * (e_a a ⬝ᵥ fun l => X l j)) -
          D⁻¹ * e_close i * (e_close ⬝ᵥ fun l => X l j) := by
      simp only [K, Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.vecMulVec_apply, Matrix.of_apply, dotProduct, sub_mul,
        Finset.sum_sub_distrib]
      congr 1
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    rw [hcol_eq, Matrix.zero_apply]
    fin_cases j
    · change (∑ a : Fin (k - 1), (d_a a)⁻¹ * e_a a i * (e_a a ⬝ᵥ fun l => X l 0)) -
          D⁻¹ * e_close i * (e_close ⬝ᵥ fun l => X l 0) = 0
      have h0a : ∀ a : Fin (k - 1), (e_a a ⬝ᵥ fun l => X l 0) = 0 := fun a => by
        rw [hdot_ea]
        change r ⟨a.1 + 1, by omega⟩ / r ⟨a.1 + 1, by omega⟩ -
          r ⟨a.1, by omega⟩ / r ⟨a.1, by omega⟩ = 0
        rw [div_self (hr_pos _).ne', div_self (hr_pos _).ne', sub_self]
      have h0c : (e_close ⬝ᵥ fun l => X l 0) = 0 := by
        rw [hdot_ec]
        change r ⟨k - 1, by omega⟩ / r ⟨k - 1, by omega⟩ -
          r ⟨0, by omega⟩ / r ⟨0, by omega⟩ = 0
        rw [div_self (hr_pos _).ne', div_self (hr_pos _).ne', sub_self]
      simp [h0a, h0c]
    · change (∑ a : Fin (k - 1), (d_a a)⁻¹ * e_a a i * (e_a a ⬝ᵥ fun l => X l 1)) -
          D⁻¹ * e_close i * (e_close ⬝ᵥ fun l => X l 1) = 0
      have h1a : ∀ a : Fin (k - 1), (e_a a ⬝ᵥ fun l => X l 1) = d_a a := fun a => hdot_ea a _
      have h1c : (e_close ⬝ᵥ fun l => X l 1) = D := hdot_ec _
      simp_rw [h1a, h1c]
      have hsimp_a : ∀ a : Fin (k - 1), (d_a a)⁻¹ * e_a a i * d_a a = e_a a i := fun a => by
        have hda_ne : d_a a ≠ 0 := (hd_pos a).ne'
        rw [mul_right_comm, inv_mul_cancel₀ hda_ne, one_mul]
      have hsimp_c : D⁻¹ * e_close i * D = e_close i := by
        have hD_ne : D ≠ 0 := hD_pos.ne'
        rw [mul_right_comm, inv_mul_cancel₀ hD_ne, one_mul]
      simp_rw [hsimp_a, hsimp_c]
      let f_i : Fin k → ℝ := fun a => if i = v a then (r a)⁻¹ else 0
      have hea_diff : ∀ a : Fin (k - 1),
          e_a a i = f_i ⟨a.1 + 1, by omega⟩ - f_i ⟨a.1, by omega⟩ := by
        intro a
        have hne_v : v ⟨a.1, by omega⟩ ≠ v ⟨a.1 + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
        dsimp [e_a, f_i]
        by_cases h1 : i = v ⟨a.1, by omega⟩
        · subst h1; simp [hne_v]
        · by_cases h2 : i = v ⟨a.1 + 1, by omega⟩
          · subst h2; simp [hne_v.symm]
          · simp [h1, h2]
      have hec_diff : e_close i = f_i ⟨k - 1, by omega⟩ - f_i ⟨0, by omega⟩ := by
        have hne_v : v ⟨0, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
        dsimp [e_close, f_i]
        by_cases h1 : i = v ⟨0, by omega⟩
        · subst h1; simp [hne_v]
        · by_cases h2 : i = v ⟨k - 1, by omega⟩
          · subst h2; simp [hne_v.symm]
          · simp [h1, h2]
      simp_rw [hea_diff]
      rw [htele f_i, ← hec_diff, sub_self]
  exact not_hasMLE_of_psd_kernel G (Matrix.of X) K hKsym hKpsd hK0 hKX

private lemma not_mem_mltSet_two_of_cycle {n k : ℕ} (G : Graph n) (hk : 3 ≤ k)
    (v : Fin k → Fin n) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, G.Adj (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩)) :
    ¬ (∀ᵐ X ∂(volume : Measure (Vertex n → Fin 2 → ℝ)), HasMLE G X) := by
  classical
  intro hae
  let Ω : Set (Vertex n → Fin 2 → ℝ) :=
    {X | (∀ a : Fin k, 0 < X (v a) 0) ∧
      ∀ a : Fin (k - 1),
        X (v ⟨a.1, by omega⟩) 1 * X (v ⟨a.1 + 1, by omega⟩) 0 <
          X (v ⟨a.1 + 1, by omega⟩) 1 * X (v ⟨a.1, by omega⟩) 0}
  have hcont_e : ∀ (i : Vertex n) (j : Fin 2), Continuous (fun X : Vertex n → Fin 2 → ℝ => X i j) :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen {X : Vertex n → Fin 2 → ℝ | ∀ a : Fin k, 0 < X (v a) 0} := by
      have : {X : Vertex n → Fin 2 → ℝ | ∀ a : Fin k, 0 < X (v a) 0} =
          ⋂ a : Fin k, {X : Vertex n → Fin 2 → ℝ | 0 < X (v a) 0} := by ext X; simp
      rw [this]
      exact isOpen_iInter_of_finite fun a =>
        isOpen_lt continuous_const (hcont_e (v a) 0)
    have h2 : IsOpen {X : Vertex n → Fin 2 → ℝ | ∀ a : Fin (k - 1),
        X (v ⟨a.1, by omega⟩) 1 * X (v ⟨a.1 + 1, by omega⟩) 0 <
          X (v ⟨a.1 + 1, by omega⟩) 1 * X (v ⟨a.1, by omega⟩) 0} := by
      have : {X : Vertex n → Fin 2 → ℝ | ∀ a : Fin (k - 1),
          X (v ⟨a.1, by omega⟩) 1 * X (v ⟨a.1 + 1, by omega⟩) 0 <
            X (v ⟨a.1 + 1, by omega⟩) 1 * X (v ⟨a.1, by omega⟩) 0} =
          ⋂ a : Fin (k - 1), {X : Vertex n → Fin 2 → ℝ |
            X (v ⟨a.1, by omega⟩) 1 * X (v ⟨a.1 + 1, by omega⟩) 0 <
              X (v ⟨a.1 + 1, by omega⟩) 1 * X (v ⟨a.1, by omega⟩) 0} := by ext X; simp
      rw [this]
      exact isOpen_iInter_of_finite fun a =>
        isOpen_lt
          ((hcont_e (v ⟨a.1, by omega⟩) 1).mul (hcont_e (v ⟨a.1 + 1, by omega⟩) 0))
          ((hcont_e (v ⟨a.1 + 1, by omega⟩) 1).mul (hcont_e (v ⟨a.1, by omega⟩) 0))
    exact h1.inter h2
  have hΩ_ne : Ω.Nonempty := by
    let X₀ : Vertex n → Fin 2 → ℝ := fun i j =>
      if h : ∃ a : Fin k, v a = i then
        Fin.cases (motive := fun _ => ℝ) (1 : ℝ) (fun _ => ((Classical.choose h).1 : ℝ)) j
      else 0
    refine ⟨X₀, fun a => ?_, fun a => ?_⟩
    · have hex : ∃ a' : Fin k, v a' = v a := ⟨a, rfl⟩
      simp [X₀, hex]
    · have h1 : ∃ a' : Fin k, v a' = v ⟨a.1, by omega⟩ := ⟨⟨a.1, by omega⟩, rfl⟩
      have h2 : ∃ a' : Fin k, v a' = v ⟨a.1 + 1, by omega⟩ := ⟨⟨a.1 + 1, by omega⟩, rfl⟩
      have hc1 : Classical.choose h1 = ⟨a.1, by omega⟩ := hv_inj (Classical.choose_spec h1)
      have hc2 : Classical.choose h2 = ⟨a.1 + 1, by omega⟩ := hv_inj (Classical.choose_spec h2)
      have hsucc : (1 : Fin 2) = Fin.succ 0 := rfl
      simp only [X₀, dif_pos h1, dif_pos h2, hsucc, Fin.cases_zero, Fin.cases_succ, hc1, hc2, mul_one]
      exact_mod_cast Nat.lt_succ_self a.1
  have hΩ_pos : (0 : ENNReal) < volume Ω := hΩ_open.measure_pos volume hΩ_ne
  have hsub : Ω ⊆ {X : Vertex n → Fin 2 → ℝ | ¬ HasMLE G X} := by
    intro X ⟨hXpos, hXslope⟩
    exact not_hasMLE_of_cycle_cone G hk v hv_inj hv_adj X hXpos hXslope
  have hzero : volume Ω = 0 := measure_mono_null hsub (MeasureTheory.ae_iff.mp hae)
  exact hΩ_pos.ne' hzero

private lemma mlt_eq_gcr_of_le_three {n : ℕ} (hn : 0 < n) (G : Graph n) (h3 : gcr G ≤ 3) :
    mlt G = gcr G := by
  obtain ⟨hle, hmlt_pos⟩ := mlt_le_gcr hn G
  obtain ⟨hgcr_pos, _, _⟩ := gcr_mem_and_le hn G
  have hm_mem : mlt G ∈ {r : ℕ | 0 < r ∧
      ∀ᵐ X ∂(volume : Measure (Vertex n → Fin r → ℝ)), HasMLE G X} := by
    have hne : ({r : ℕ | 0 < r ∧
        ∀ᵐ X ∂(volume : Measure (Vertex n → Fin r → ℝ)), HasMLE G X} : Set ℕ).Nonempty := by
      have := mlt_le_gcr hn G
      refine ⟨gcr G, hgcr_pos, ?_⟩
      obtain ⟨U₀, hU₀⟩ := exists_injective_sample_of_gcr hn G
      filter_upwards [ae_injective_sample_of_exists G U₀ hU₀] with X hX
      obtain ⟨Sig, hSig, hobs⟩ := exists_posDef_matching_observed hn hgcr_pos G X hX
      exact hasMLE_of_exists_posDef hn G X Sig hSig hobs
    exact Nat.sInf_mem hne
  have htrans : ∀ {a b : ℕ}, a = b →
      (∀ᵐ X ∂(volume : Measure (Vertex n → Fin a → ℝ)), HasMLE G X) →
      ∀ᵐ X ∂(volume : Measure (Vertex n → Fin b → ℝ)), HasMLE G X := by
    rintro _ _ rfl h; exact h
  have hgcr_cases : gcr G = 1 ∨ gcr G = 2 ∨ gcr G = 3 := by omega
  rcases hgcr_cases with h1 | h2 | h3'
  · omega
  · have hne1 : mlt G ≠ 1 := by
      intro hm1
      obtain ⟨u, v, huv⟩ := exists_edge_of_two_le_gcr hn G (by omega)
      have hae1 : ∀ᵐ X ∂(volume : Measure (Vertex n → Fin 1 → ℝ)), HasMLE G X :=
        htrans hm1 hm_mem.2
      exact not_mem_mltSet_one_of_adj G huv hae1
    omega
  · obtain ⟨k, v, hk3, hv_inj, hv_adj⟩ := exists_cycle_of_three_le_gcr hn G (by omega)
    have hne1 : mlt G ≠ 1 := by
      intro hm1
      have huv : G.Adj (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) := by
        have h := hv_adj ⟨0, by omega⟩
        have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hmod] using h
      have hae1 : ∀ᵐ X ∂(volume : Measure (Vertex n → Fin 1 → ℝ)), HasMLE G X :=
        htrans hm1 hm_mem.2
      exact not_mem_mltSet_one_of_adj G huv hae1
    have hne2 : mlt G ≠ 2 := by
      intro hm2
      have hae2 : ∀ᵐ X ∂(volume : Measure (Vertex n → Fin 2 → ℝ)), HasMLE G X :=
        htrans hm2 hm_mem.2
      exact not_mem_mltSet_two_of_cycle G hk3 v hv_inj hv_adj hae2
    omega

end OMA.Arxiv210802185H1

/- ============================================================================
   SECTION 7: Main Theorem
   ============================================================================ -/

theorem OMA.solution : OMA.R_arxiv_2108_02185_R2.H1 := by
  intro n hn G
  exact ⟨(OMA.Arxiv210802185H1.mlt_le_gcr hn G).1,
    OMA.Arxiv210802185H1.mlt_eq_gcr_of_le_three hn G,
    fun d hd hgcr => OMA.Arxiv210802185H1.dep_of_gcr_eq_add_two hn G hd hgcr⟩


