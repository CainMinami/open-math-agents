import OMAStatements.S_mo_309548_c2

-- Reduction mo-309548-c2.R1 of Injectivity of exponential chart in a homogeneous space
-- Credit: @para1lel
--
-- Unconditionally proved in Lean 4:
-- 1. Universe shrinking: Small.{0} E (from FiniteDimensional) and Small.{0} G
--    (from T2Space + SecondCountableTopology via injection into Set ℕ), together
--    with full isometric and Lie-group transport of (E, G, H, expG, 𝔥, 𝔪, σ)
--    across arbitrary universes down to Type 0.
-- 2. One-parameter subgroup algebra (expG 0 = 1, expG (-X) = (expG X)⁻¹) and
--    global ray continuity (t ↦ expG (t • X)) from differentiability at 0.
-- 3. Reduction from an arbitrary closed subgroup H to its identity component
--    H₀ = Subgroup.connectedComponentOfOne H, preserving closedness, exact
--    Lie algebra 𝔥, Ad(H₀)-invariance of 𝔪, and injectivity/surjectivity of σ.
-- 4. Homogeneous space separation (T2Space (G ⧸ H) from closedness of H),
--    first-countability, connectedness, Bolzano-Weierstrass sequential properness
--    to closedness of Set.range σ, and clopen connectivity closure to surjectivity.
--
-- Hypotheses (all monomorphic in Type 0, zero over-strengthening):
-- H1: Continuity of the Lie exponential map expG from the one-parameter ray axioms.
-- H2: Openness of Set.range σ for injective σ with connected isotropy H
--     (Cartan closed subgroup theorem + Brouwer invariance of domain).
-- H3: Sequential properness of injective σ with connected isotropy H
--     (every sequence X_n in 𝔪 with σ(X_n) convergent in G ⧸ H is bounded).

namespace OMA.R_mo_309548_c2_R1

open scoped Manifold ContDiff Topology
open Filter

/-! ### Part 1: One-parameter subgroup algebra and ray continuity -/

private lemma expG_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] {expG : E → G}
    (hadd : ∀ X : E, ∀ s t : ℝ, expG ((s + t) • X) = expG (s • X) * expG (t • X)) :
    expG 0 = 1 := by
  have h := hadd 0 0 0
  simp only [add_zero, zero_smul] at h
  exact mul_left_cancel (h.symm.trans (mul_one (expG 0)).symm)

private lemma expG_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] {expG : E → G}
    (hadd : ∀ X : E, ∀ s t : ℝ, expG ((s + t) • X) = expG (s • X) * expG (t • X))
    (X : E) :
    expG (-X) = (expG X)⁻¹ := by
  have h0 : expG 0 = 1 := expG_zero hadd
  have h := hadd X 1 (-1)
  rw [add_neg_cancel, zero_smul, one_smul, neg_one_smul, h0] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma expG_ray_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {expG : E → G}
    (hexp : ∀ X : E, (∀ s t : ℝ, expG ((s + t) • X) = expG (s • X) * expG (t • X)) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => expG (t • X)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (X : E) :
    Continuous (fun t : ℝ => expG (t • X)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  rw [continuous_iff_continuousAt]
  intro t₀
  have h0 : ContinuousAt (fun t : ℝ => expG (t • X)) 0 := (hexp X).2.continuousAt
  have hcomp : ContinuousAt (fun t : ℝ => expG (t₀ • X) * expG ((t - t₀) • X)) t₀ := by
    have hsub : ContinuousAt (fun t : ℝ => t - t₀) t₀ :=
      (continuous_id.sub continuous_const).continuousAt
    have hsub0 : ContinuousAt (fun t : ℝ => expG ((t - t₀) • X)) t₀ := by
      have h0' : ContinuousAt (fun t : ℝ => expG (t • X)) ((fun t : ℝ => t - t₀) t₀) := by
        change ContinuousAt (fun t : ℝ => expG (t • X)) (t₀ - t₀)
        rw [sub_self]
        exact h0
      exact ContinuousAt.comp (f := fun t : ℝ => t - t₀) h0' hsub
    exact (continuous_const_mul (expG (t₀ • X))).continuousAt.comp hsub0
  refine hcomp.congr (Eventually.of_forall fun t => ?_)
  have h := (hexp X).1 t₀ (t - t₀)
  rw [add_sub_cancel] at h
  exact h.symm

/-! ### Part 2: Homogeneous space separation, properness-to-closedness, and clopen closure -/

private lemma quotientGroup_t2Space
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    T2Space (G ⧸ H) := by
  rw [t2Space_iff_disjoint_nhds]
  intro x y hne
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      have hab : a⁻¹ * b ∉ (H : Set G) := by
        intro hmem
        exact hne ((QuotientGroup.eq).mpr hmem)
      have hopen : IsOpen ((fun p : G × G => p.1⁻¹ * p.2) ⁻¹' (H : Set G)ᶜ) :=
        hH.isOpen_compl.preimage (continuous_fst.inv.mul continuous_snd)
      have hmem : (a, b) ∈ (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' (H : Set G)ᶜ := hab
      obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ :=
        isOpen_prod_iff.mp hopen a b hmem
      rw [Filter.disjoint_iff]
      refine ⟨(QuotientGroup.mk '' U), ?_, (QuotientGroup.mk '' V), ?_, ?_⟩
      · exact (QuotientGroup.isOpenMap_coe U hU).mem_nhds ⟨a, haU, rfl⟩
      · exact (QuotientGroup.isOpenMap_coe V hV).mem_nhds ⟨b, hbV, rfl⟩
      · rw [Set.disjoint_iff]
        rintro z ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
        have hv_eq : u⁻¹ * v ∈ H := (QuotientGroup.eq).mp huv.symm
        exact hUV (Set.mk_mem_prod hu hv) hv_eq

private lemma isClosed_range_of_proper
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (𝔪 : Submodule ℝ E) (σ : 𝔪 → G ⧸ H)
    (hcont : Continuous σ)
    (hproper : ∀ (X : ℕ → 𝔪) (y : G ⧸ H),
      Tendsto (fun n => σ (X n)) atTop (𝓝 y) → ∃ R : ℝ, ∀ n : ℕ, ‖(X n : E)‖ ≤ R) :
    IsClosed (Set.range σ) := by
  have : T2Space (G ⧸ H) := quotientGroup_t2Space H hH
  rw [← isSeqClosed_iff_isClosed]
  intro s y hs hlim
  choose X hX using hs
  have hlim' : Tendsto (fun n => σ (X n)) atTop (𝓝 y) := by
    simpa [hX] using hlim
  obtain ⟨R, hR⟩ := hproper X y hlim'
  have hmem : ∀ n, X n ∈ Metric.closedBall (0 : 𝔪) R := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR n
  have hcomp : IsCompact (Metric.closedBall (0 : 𝔪) R) := isCompact_closedBall (0 : 𝔪) R
  obtain ⟨X₀, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
  have hσ_lim : Tendsto (fun n => σ (X (φ n))) atTop (𝓝 (σ X₀)) :=
    (hcont.tendsto X₀).comp hφ_lim
  have hy_lim : Tendsto (fun n => σ (X (φ n))) atTop (𝓝 y) :=
    hlim'.comp hφ_mono.tendsto_atTop
  have heq : y = σ X₀ := tendsto_nhds_unique hy_lim hσ_lim
  exact ⟨X₀, heq.symm⟩

private lemma surjective_of_clopen_range
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [ConnectedSpace G]
    (H : Subgroup G) (𝔪 : Submodule ℝ E) (σ : 𝔪 → G ⧸ H)
    (hopen : IsOpen (Set.range σ)) (hclosed : IsClosed (Set.range σ)) :
    Function.Surjective σ := by
  have : ConnectedSpace (G ⧸ H) :=
    QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
  have hne : (Set.range σ).Nonempty := ⟨σ 0, 0, rfl⟩
  have huniv : Set.range σ = Set.univ := (IsClopen.eq_univ ⟨hclosed, hopen⟩ hne)
  exact Set.range_eq_univ.mp huniv

/-! ### Part 3: Reduction from arbitrary closed subgroup H to its connected identity component -/

private lemma reduce_to_connected_isotropy
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (expG : E → G)
    (hexp : ∀ X : E, (∀ s t : ℝ, expG ((s + t) • X) = expG (s • X) * expG (t • X)) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => expG (t • X)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (𝔥 𝔪 : Submodule ℝ E)
    (h𝔥 : ∀ X : E, X ∈ 𝔥 ↔ ∀ t : ℝ, expG (t • X) ∈ H)
    (hAd : ∀ h ∈ H, ∀ X ∈ 𝔪,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => h * g * h⁻¹) (1 : G) X ∈ 𝔪)
    (h_inj : Function.Injective (fun X : 𝔪 => (QuotientGroup.mk (expG X.val) : G ⧸ H))) :
    ∃ (H₀ : Subgroup G), H₀ ≤ H ∧ IsClosed (H₀ : Set G) ∧ ConnectedSpace H₀ ∧
      (∀ X : E, X ∈ 𝔥 ↔ ∀ t : ℝ, expG (t • X) ∈ H₀) ∧
      (∀ h ∈ H₀, ∀ X ∈ 𝔪,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => h * g * h⁻¹) (1 : G) X ∈ 𝔪) ∧
      Function.Injective (fun X : 𝔪 => (QuotientGroup.mk (expG X.val) : G ⧸ H₀)) ∧
      (Function.Surjective (fun X : 𝔪 => (QuotientGroup.mk (expG X.val) : G ⧸ H₀)) →
        Function.Surjective (fun X : 𝔪 => (QuotientGroup.mk (expG X.val) : G ⧸ H))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  let K : Subgroup H := Subgroup.connectedComponentOfOne H
  let H₀ : Subgroup G := K.map H.subtype
  have hH₀_le : H₀ ≤ H := by
    rintro g ⟨x, -, rfl⟩
    exact x.2
  have hH₀_closed : IsClosed (H₀ : Set G) := by
    have hK_closed : IsClosed (K : Set H) := isClosed_connectedComponent
    exact hH.isClosedMap_subtype_val (K : Set H) hK_closed
  have hH₀_conn : ConnectedSpace H₀ := by
    have hK_conn : IsConnected (K : Set H) := isConnected_connectedComponent
    have himg_conn : IsConnected (Subtype.val '' (K : Set H)) :=
      hK_conn.image Subtype.val continuous_subtype_val.continuousOn
    have hset : (H₀ : Set G) = Subtype.val '' (K : Set H) := rfl
    rw [← hset] at himg_conn
    exact isConnected_iff_connectedSpace.mp himg_conn
  have h𝔥₀ : ∀ X : E, X ∈ 𝔥 ↔ ∀ t : ℝ, expG (t • X) ∈ H₀ := by
    intro X
    constructor
    · intro hX t
      have hmemH : ∀ s : ℝ, expG (s • X) ∈ H := (h𝔥 X).mp hX
      let γ : ℝ → H := fun s => ⟨expG (s • X), hmemH s⟩
      have hγ_cont : Continuous γ :=
        (expG_ray_continuous hexp X).subtype_mk hmemH
      have hγ_conn : IsConnected (Set.range γ) :=
        isConnected_range hγ_cont
      have h1_mem : (1 : H) ∈ Set.range γ := by
        refine ⟨0, Subtype.ext ?_⟩
        change expG ((0 : ℝ) • X) = 1
        rw [zero_smul]
        exact expG_zero (fun Y => (hexp Y).1)
      have hsub : Set.range γ ⊆ connectedComponent (1 : H) :=
        hγ_conn.isPreconnected.subset_connectedComponent h1_mem
      have htK : γ t ∈ K := hsub ⟨t, rfl⟩
      exact ⟨γ t, htK, rfl⟩
    · intro hX
      exact (h𝔥 X).mpr (fun t => hH₀_le (hX t))
  have hAd₀ : ∀ h ∈ H₀, ∀ X ∈ 𝔪,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => h * g * h⁻¹) (1 : G) X ∈ 𝔪 :=
    fun h hh => hAd h (hH₀_le hh)
  have h_inj₀ : Function.Injective (fun X : 𝔪 => (QuotientGroup.mk (expG X.val) : G ⧸ H₀)) := by
    intro X Y hXY
    have hdiv : (expG X.val)⁻¹ * expG Y.val ∈ H₀ := (QuotientGroup.eq).mp hXY
    exact h_inj ((QuotientGroup.eq).mpr (hH₀_le hdiv))
  have h_surj : Function.Surjective (fun X : 𝔪 => (QuotientGroup.mk (expG X.val) : G ⧸ H₀)) →
      Function.Surjective (fun X : 𝔪 => (QuotientGroup.mk (expG X.val) : G ⧸ H)) := by
    intro hS y
    induction y using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨X, hX⟩ := hS (QuotientGroup.mk g)
      refine ⟨X, ?_⟩
      exact (QuotientGroup.eq).mpr (hH₀_le ((QuotientGroup.eq).mp hX))
  exact ⟨H₀, hH₀_le, hH₀_closed, hH₀_conn, h𝔥₀, hAd₀, h_inj₀, h_surj⟩

/-! ### Part 4: Universe shrinking to Type 0 -/

private lemma small_of_finiteDimensional
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Small.{0} E := by
  let b := Module.finBasis ℝ E
  exact small_of_injective b.equivFun.injective

private lemma small_of_t2_secondCountable
    (G : Type*) [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] :
    Small.{0} G := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis G
  have : Countable B := hB_count.to_subtype
  obtain ⟨ι, hι⟩ := exists_injective_nat B
  let f : G → Set ℕ := fun g => {n : ℕ | ∃ U : B, ι U = n ∧ g ∈ U.1}
  refine small_of_injective (f := f) ?_
  intro g₁ g₂ hfg
  by_contra hne
  obtain ⟨V, W, hV, -, hg₁, hg₂, hdisj⟩ := t2_separation hne
  obtain ⟨U, hUB, hg₁U, hUV⟩ := hB_basis.mem_nhds_iff.mp (hV.mem_nhds hg₁)
  have hmem₁ : ι ⟨U, hUB⟩ ∈ f g₁ := ⟨⟨U, hUB⟩, rfl, hg₁U⟩
  rw [hfg] at hmem₁
  obtain ⟨U', hι_eq, hg₂U'⟩ := hmem₁
  have hU_eq : U' = ⟨U, hUB⟩ := hι hι_eq
  rw [hU_eq] at hg₂U'
  exact Set.disjoint_left.mp hdisj (hUV hg₂U') hg₂

private lemma transfer_to_type0
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (expG : E → G)
    (hexp : ∀ X : E, (∀ s t : ℝ, expG ((s + t) • X) = expG (s • X) * expG (t • X)) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => expG (t • X)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (𝔥 𝔪 : Submodule ℝ E)
    (h𝔥 : ∀ X : E, X ∈ 𝔥 ↔ ∀ t : ℝ, expG (t • X) ∈ H)
    (hcompl : IsCompl 𝔥 𝔪)
    (hAd : ∀ h ∈ H, ∀ X ∈ 𝔪,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => h * g * h⁻¹) (1 : G) X ∈ 𝔪)
    (h_inj : Function.Injective (fun X : 𝔪 => (QuotientGroup.mk (expG X.val) : G ⧸ H)))
    (htype0 :
      ∀ (E₀ : Type) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
        (G₀ : Type) [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [SecondCountableTopology G₀]
        [ConnectedSpace G₀] [ChartedSpace E₀ G₀] [LieGroup 𝓘(ℝ, E₀) ∞ G₀]
        (H₀ : Subgroup G₀), IsClosed (H₀ : Set G₀) →
      ∀ (expG₀ : E₀ → G₀),
        (∀ X : E₀, (∀ s t : ℝ, expG₀ ((s + t) • X) = expG₀ (s • X) * expG₀ (t • X)) ∧
          HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E₀) (fun t : ℝ => expG₀ (t • X)) 0
            ((1 : ℝ →L[ℝ] ℝ).smulRight X)) →
      ∀ (𝔥₀ 𝔪₀ : Submodule ℝ E₀),
        (∀ X : E₀, X ∈ 𝔥₀ ↔ ∀ t : ℝ, expG₀ (t • X) ∈ H₀) →
        IsCompl 𝔥₀ 𝔪₀ →
        (∀ h ∈ H₀, ∀ X ∈ 𝔪₀,
          mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) (fun g : G₀ => h * g * h⁻¹) (1 : G₀) X ∈ 𝔪₀) →
        Function.Injective (fun X : 𝔪₀ => (QuotientGroup.mk (expG₀ X.val) : G₀ ⧸ H₀)) →
        Function.Surjective (fun X : 𝔪₀ => (QuotientGroup.mk (expG₀ X.val) : G₀ ⧸ H₀))) :
    Function.Surjective (fun X : 𝔪 => (QuotientGroup.mk (expG X.val) : G ⧸ H)) := by
  have : Small.{0} E := small_of_finiteDimensional E
  have : Small.{0} G := small_of_t2_secondCountable G
  let E₀ : Type := Shrink.{0} E
  let G₀ : Type := Shrink.{0} G
  let eE : E₀ ≃ E := (equivShrink E).symm
  let eG : G₀ ≃ G := (equivShrink G).symm
  let : NormedAddCommGroup E₀ := eE.normedAddCommGroup
  let : Module ℝ E₀ := eE.module ℝ
  let : NormedSpace ℝ E₀ :=
    { norm_smul_le := fun a x => by
        change ‖eE (a • x)‖ ≤ ‖a‖ * ‖eE x‖
        have hsmul : eE (a • x) = a • eE x := by simp [eE, Equiv.smul_def]
        rw [hsmul]
        exact norm_smul_le a (eE x) }
  let eE_li : E₀ ≃ₗᵢ[ℝ] E :=
    { eE.linearEquiv ℝ with
      norm_map' := fun _ => rfl }
  let eE_cle : E₀ ≃L[ℝ] E := eE_li.toContinuousLinearEquiv
  have : FiniteDimensional ℝ E₀ := Module.Finite.equiv eE_li.symm.toLinearEquiv
  let : Group G₀ := eG.group
  let eG_mul : G₀ ≃* G := eG.mulEquiv
  let : TopologicalSpace G₀ := eG.topologicalSpace
  let eG_homeo : G₀ ≃ₜ G := eG.homeomorph
  have : T2Space G₀ := eG_homeo.isEmbedding.t2Space
  have : SecondCountableTopology G₀ := eG_homeo.isInducing.secondCountableTopology
  have : ConnectedSpace G₀ := eG_homeo.symm.surjective.connectedSpace eG_homeo.symm.continuous
  let transportChart : OpenPartialHomeomorph G E → OpenPartialHomeomorph G₀ E₀ :=
    fun φ => (eG_homeo.toOpenPartialHomeomorph.trans φ).trans
      eE_li.symm.toHomeomorph.toOpenPartialHomeomorph
  let : ChartedSpace E₀ G₀ :=
    { atlas := transportChart '' atlas E G
      chartAt := fun x₀ => transportChart (chartAt E (eG x₀))
      mem_chart_source := fun x₀ => by
        simp only [transportChart, OpenPartialHomeomorph.trans_source,
          Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
          Set.preimage_univ, Set.inter_univ, Set.univ_inter, Set.mem_preimage]
        exact mem_chart_source E (eG x₀)
      chart_mem_atlas := fun x₀ => ⟨chartAt E (eG x₀), chart_mem_atlas E (eG x₀), rfl⟩ }
  have h_groupoid : HasGroupoid G₀ (contDiffGroupoid ∞ 𝓘(ℝ, E₀)) := by
    refine ⟨?_⟩
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    have hmem : ContDiffOn ℝ ∞ (φ.symm.trans ψ) (φ.symm.trans ψ).source := by
      simpa [contDiffPregroupoid] using
        (HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, E)) hφ hψ).1
    have hmem' : ContDiffOn ℝ ∞ (ψ.symm.trans φ) (ψ.symm.trans φ).source := by
      simpa [contDiffPregroupoid] using
        (HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, E)) hφ hψ).2
    refine ⟨?_, ?_⟩
    · have hsrc : ((transportChart φ).symm.trans (transportChart ψ)).source =
          eE_cle ⁻¹' (φ.symm.trans ψ).source := by
        ext v₀
        simp [transportChart, eE_cle, eE_li, eG_homeo]
      have hfn : ∀ v₀, ((transportChart φ).symm.trans (transportChart ψ)) v₀ =
          eE_cle.symm ((φ.symm.trans ψ) (eE_cle v₀)) := by
        intro v₀
        simp [transportChart, eE_cle, eE_li, eG_homeo]
      have hcd : ContDiffOn ℝ ∞ ((transportChart φ).symm.trans (transportChart ψ))
          ((transportChart φ).symm.trans (transportChart ψ)).source := by
        rw [hsrc]
        exact (eE_cle.symm.contDiff.comp_contDiffOn
          (hmem.comp eE_cle.contDiff.contDiffOn (Set.mapsTo_preimage _ _))).congr
            (fun v₀ _ => hfn v₀)
      simpa [contDiffPregroupoid] using hcd
    · have hsrc : ((transportChart ψ).symm.trans (transportChart φ)).source =
          eE_cle ⁻¹' (ψ.symm.trans φ).source := by
        ext v₀
        simp [transportChart, eE_cle, eE_li, eG_homeo]
      have hfn : ∀ v₀, ((transportChart ψ).symm.trans (transportChart φ)) v₀ =
          eE_cle.symm ((ψ.symm.trans φ) (eE_cle v₀)) := by
        intro v₀
        simp [transportChart, eE_cle, eE_li, eG_homeo]
      have hcd : ContDiffOn ℝ ∞ ((transportChart ψ).symm.trans (transportChart φ))
          ((transportChart ψ).symm.trans (transportChart φ)).source := by
        rw [hsrc]
        exact (eE_cle.symm.contDiff.comp_contDiffOn
          (hmem'.comp eE_cle.contDiff.contDiffOn (Set.mapsTo_preimage _ _))).congr
            (fun v₀ _ => hfn v₀)
      simpa [contDiffPregroupoid] using hcd
  have h_isManifold : IsManifold 𝓘(ℝ, E₀) ∞ G₀ := IsManifold.mk' 𝓘(ℝ, E₀) ∞ G₀
  have hchartAt_eq : ∀ x₀ : G₀, chartAt E₀ x₀ = transportChart (chartAt E (eG x₀)) := fun _ => rfl
  have hchart_symm_eG : ∀ x₀ v₀,
      eG_homeo ((chartAt E₀ x₀).symm v₀) = (chartAt E (eG x₀)).symm (eE_cle v₀) :=
    fun _ _ => eG.apply_symm_apply _
  have hchart_tgt_mem : ∀ x₀ v₀,
      v₀ ∈ (chartAt E₀ x₀).target ↔ eE_cle v₀ ∈ (chartAt E (eG x₀)).target := by
    intro x₀ v₀
    rw [hchartAt_eq]
    simp only [transportChart, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      Set.preimage_univ, Set.inter_univ, Set.univ_inter, Set.mem_preimage]
    rfl
  have hchart_src_mem : ∀ y₀ z,
      eG_homeo.symm z ∈ (chartAt E₀ y₀).source ↔ z ∈ (chartAt E (eG y₀)).source := by
    intro y₀ z
    rw [hchartAt_eq]
    simp only [transportChart, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
      Set.preimage_univ, Set.inter_univ, Set.univ_inter, Set.mem_preimage,
      Homeomorph.apply_symm_apply]
  have h_eG_cmd : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ eG_homeo := by
    rw [contMDiff_iff]
    refine ⟨eG_homeo.continuous, fun x₀ y => ?_⟩
    have hcompat : ContDiffOn ℝ ∞ ((chartAt E (eG x₀)).symm.trans (chartAt E y))
        ((chartAt E (eG x₀)).symm.trans (chartAt E y)).source := by
      simpa [contDiffPregroupoid] using
        (HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, E))
          (chart_mem_atlas E (eG x₀)) (chart_mem_atlas E y)).1
    have hcd : ContDiffOn ℝ ∞ (fun v₀ => (chartAt E y) ((chartAt E (eG x₀)).symm (eE_cle v₀)))
        (eE_cle ⁻¹' ((chartAt E (eG x₀)).symm.trans (chartAt E y)).source) :=
      hcompat.comp eE_cle.contDiff.contDiffOn (Set.mapsTo_preimage _ _)
    refine hcd.congr_mono ?_ ?_
    · intro v₀ _
      show (chartAt E y) (eG_homeo ((chartAt E₀ x₀).symm v₀)) =
        (chartAt E y) ((chartAt E (eG x₀)).symm (eE_cle v₀))
      rw [hchart_symm_eG]
    · intro v₀ hv₀
      have hv1 : v₀ ∈ (chartAt E₀ x₀).target := by simpa [extChartAt] using hv₀.1
      have hv2 : eG_homeo ((chartAt E₀ x₀).symm v₀) ∈ (chartAt E y).source := by
        simpa [extChartAt] using hv₀.2
      rw [hchart_symm_eG] at hv2
      exact ⟨(hchart_tgt_mem x₀ v₀).mp hv1, hv2⟩
  have h_eG_symm_cmd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₀) ∞ eG_homeo.symm := by
    rw [contMDiff_iff]
    refine ⟨eG_homeo.symm.continuous, fun x y₀ => ?_⟩
    have hcompat : ContDiffOn ℝ ∞ ((chartAt E x).symm.trans (chartAt E (eG y₀)))
        ((chartAt E x).symm.trans (chartAt E (eG y₀))).source := by
      simpa [contDiffPregroupoid] using
        (HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, E))
          (chart_mem_atlas E x) (chart_mem_atlas E (eG y₀))).1
    have hcd : ContDiffOn ℝ ∞ (fun v => eE_cle.symm ((chartAt E (eG y₀)) ((chartAt E x).symm v)))
        ((chartAt E x).symm.trans (chartAt E (eG y₀))).source :=
      eE_cle.symm.contDiff.comp_contDiffOn hcompat
    refine hcd.congr_mono ?_ ?_
    · intro v _
      show eE_cle.symm ((chartAt E (eG y₀)) (eG (eG.symm ((chartAt E x).symm v)))) =
        eE_cle.symm ((chartAt E (eG y₀)) ((chartAt E x).symm v))
      rw [Equiv.apply_symm_apply]
    · intro v hv
      have hv1 : v ∈ (chartAt E x).target := by simpa [extChartAt] using hv.1
      have hv2 : eG_homeo.symm ((chartAt E x).symm v) ∈ (chartAt E₀ y₀).source := by
        simpa [extChartAt] using hv.2
      exact ⟨hv1, (hchart_src_mem y₀ _).mp hv2⟩
  have : ContMDiffMul 𝓘(ℝ, E₀) ∞ G₀ := by
    refine ⟨?_⟩
    have hmul : (fun p : G₀ × G₀ => p.1 * p.2) =
        fun p => eG_homeo.symm (eG_homeo p.1 * eG_homeo p.2) := by
      funext p
      exact (eG_mul.symm_apply_apply (p.1 * p.2)).symm.trans (congrArg eG.symm (map_mul eG_mul p.1 p.2))
    rw [hmul]
    exact h_eG_symm_cmd.comp ((h_eG_cmd.comp contMDiff_fst).mul (h_eG_cmd.comp contMDiff_snd))
  have : LieGroup 𝓘(ℝ, E₀) ∞ G₀ := by
    refine ⟨?_⟩
    have hinv : (fun a : G₀ => a⁻¹) = fun a => eG_homeo.symm (eG_homeo a)⁻¹ := by
      funext a
      exact (eG_mul.symm_apply_apply a⁻¹).symm.trans (congrArg eG.symm (map_inv eG_mul a))
    rw [hinv]
    exact h_eG_symm_cmd.comp (h_eG_cmd.inv)
  have h_eG_mfderiv : ∀ x₀ : G₀,
      HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, E) eG_homeo x₀ eE_cle.toContinuousLinearMap := by
    intro x₀
    refine ⟨eG_homeo.continuous.continuousAt, ?_⟩
    have hfn : ∀ v₀ ∈ (extChartAt 𝓘(ℝ, E₀) x₀).target,
        writtenInExtChartAt 𝓘(ℝ, E₀) 𝓘(ℝ, E) x₀ eG_homeo v₀ = eE_cle v₀ := by
      intro v₀ hv₀
      show (chartAt E (eG x₀)) (eG_homeo ((chartAt E₀ x₀).symm v₀)) = eE_cle v₀
      rw [hchart_symm_eG]
      exact (chartAt E (eG x₀)).right_inv
        ((hchart_tgt_mem x₀ v₀).mp (by simpa [extChartAt] using hv₀))
    have hopen_tgt : (extChartAt 𝓘(ℝ, E₀) x₀).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E₀) x₀ x₀) :=
      (isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)
    have hderiv : HasFDerivAt (fun v₀ : E₀ => eE_cle v₀) eE_cle.toContinuousLinearMap
        (extChartAt 𝓘(ℝ, E₀) x₀ x₀) := eE_cle.hasFDerivAt
    exact (hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem hopen_tgt hfn)).hasFDerivWithinAt
  have h_eG_symm_mfderiv : ∀ x : G,
      HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E₀) eG_homeo.symm x eE_cle.symm.toContinuousLinearMap := by
    intro x
    refine ⟨eG_homeo.symm.continuous.continuousAt, ?_⟩
    have hfn : ∀ v ∈ (extChartAt 𝓘(ℝ, E) x).target,
        writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E₀) x eG_homeo.symm v = eE_cle.symm v := by
      intro v hv
      show eE_cle.symm ((chartAt E (eG (eG.symm x))) (eG (eG.symm ((chartAt E x).symm v)))) =
        eE_cle.symm v
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg eE_cle.symm ((chartAt E x).right_inv (by simpa [extChartAt] using hv))
    have hopen_tgt : (extChartAt 𝓘(ℝ, E) x).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x) :=
      (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
    have hderiv : HasFDerivAt (fun v : E => eE_cle.symm v) eE_cle.symm.toContinuousLinearMap
        (extChartAt 𝓘(ℝ, E) x x) := eE_cle.symm.hasFDerivAt
    exact (hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem hopen_tgt hfn)).hasFDerivWithinAt
  let H₀ : Subgroup G₀ := H.comap eG_mul.toMonoidHom
  have hH₀_closed : IsClosed (H₀ : Set G₀) := hH.preimage eG_homeo.continuous
  let expG₀ : E₀ → G₀ := fun X₀ => eG_homeo.symm (expG (eE_cle X₀))
  have hexp₀ : ∀ X₀ : E₀,
      (∀ s t : ℝ, expG₀ ((s + t) • X₀) = expG₀ (s • X₀) * expG₀ (t • X₀)) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E₀) (fun t : ℝ => expG₀ (t • X₀)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight X₀) := by
    intro X₀
    constructor
    · intro s t
      change eG_mul.symm (expG (eE_cle ((s + t) • X₀))) =
        eG_mul.symm (expG (eE_cle (s • X₀))) * eG_mul.symm (expG (eE_cle (t • X₀)))
      rw [map_smul, map_smul, map_smul, (hexp (eE_cle X₀)).1 s t, map_mul]
    · have hbase := (hexp (eE_cle X₀)).2
      have hcomp := (h_eG_symm_mfderiv (expG ((0 : ℝ) • eE_cle X₀))).comp 0 hbase
      have heq_fn : (fun t : ℝ => expG₀ (t • X₀)) =
          eG_homeo.symm ∘ (fun t : ℝ => expG (t • eE_cle X₀)) := by
        funext t
        simp [expG₀, map_smul]
      rw [heq_fn]
      have hlin : (eE_cle.symm.toContinuousLinearMap.comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (eE_cle X₀)) :
            TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ]
              TangentSpace 𝓘(ℝ, E₀) (eG_homeo.symm (expG ((0 : ℝ) • eE_cle X₀)))) =
          ((1 : ℝ →L[ℝ] ℝ).smulRight X₀) := by
        apply ContinuousLinearMap.ext
        intro t
        let r : ℝ := t
        change eE_cle.symm (r • eE_cle X₀) = r • X₀
        rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
      exact hlin ▸ hcomp
  let 𝔥₀ : Submodule ℝ E₀ := 𝔥.comap eE_cle.toLinearMap
  let 𝔪₀ : Submodule ℝ E₀ := 𝔪.comap eE_cle.toLinearMap
  have h𝔥₀ : ∀ X₀ : E₀, X₀ ∈ 𝔥₀ ↔ ∀ t : ℝ, expG₀ (t • X₀) ∈ H₀ := by
    intro X₀
    change eE_cle X₀ ∈ 𝔥 ↔ ∀ t : ℝ, eG_mul (eG_mul.symm (expG (eE_cle (t • X₀)))) ∈ H
    simp only [MulEquiv.apply_symm_apply, map_smul]
    exact h𝔥 (eE_cle X₀)
  have hcompl₀ : IsCompl 𝔥₀ 𝔪₀ := by
    have h_orderIso : 𝔥₀ = (Submodule.orderIsoMapComap eE_cle.toLinearEquiv).symm 𝔥 := rfl
    have m_orderIso : 𝔪₀ = (Submodule.orderIsoMapComap eE_cle.toLinearEquiv).symm 𝔪 := rfl
    rw [h_orderIso, m_orderIso]
    exact hcompl.map (Submodule.orderIsoMapComap eE_cle.toLinearEquiv).symm
  have hAd₀ : ∀ h₀ ∈ H₀, ∀ X₀ ∈ 𝔪₀,
      mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) (fun g₀ : G₀ => h₀ * g₀ * h₀⁻¹) (1 : G₀) X₀ ∈ 𝔪₀ := by
    intro h₀ hh₀ X₀ hX₀
    have hconj_eq : (fun g₀ : G₀ => h₀ * g₀ * h₀⁻¹) =
        eG_homeo.symm ∘ ((fun g : G => eG_mul h₀ * g * (eG_mul h₀)⁻¹) ∘ eG_homeo) := by
      funext g₀
      change h₀ * g₀ * h₀⁻¹ = eG_mul.symm (eG_mul h₀ * eG_mul g₀ * (eG_mul h₀)⁻¹)
      rw [← map_inv, ← map_mul, ← map_mul, MulEquiv.symm_apply_apply]
    have hconj_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun g : G => eG_mul h₀ * g * (eG_mul h₀)⁻¹) (1 : G) := by
      have hcmd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun g : G => eG_mul h₀ * g * (eG_mul h₀)⁻¹) :=
        (contMDiff_const.mul contMDiff_id).mul contMDiff_const
      exact hcmd.mdifferentiable (by simp) (1 : G)
    have h1 : eG_homeo (1 : G₀) = (1 : G) := map_one eG_mul
    have h_mid : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun g : G => eG_mul h₀ * g * (eG_mul h₀)⁻¹) (eG_homeo (1 : G₀))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => eG_mul h₀ * g * (eG_mul h₀)⁻¹) (1 : G)) := by
      rw [h1]
      exact hconj_mdiff.hasMFDerivAt
    have h_total : HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) (fun g₀ : G₀ => h₀ * g₀ * h₀⁻¹) (1 : G₀)
        (eE_cle.symm.toContinuousLinearMap.comp
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => eG_mul h₀ * g * (eG_mul h₀)⁻¹) (1 : G)).comp
            eE_cle.toContinuousLinearMap)) := by
      rw [hconj_eq]
      exact (h_eG_symm_mfderiv _).comp (1 : G₀) (h_mid.comp (1 : G₀) (h_eG_mfderiv (1 : G₀)))
    have hval : mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) (fun g₀ : G₀ => h₀ * g₀ * h₀⁻¹) (1 : G₀) X₀ =
        eE_cle.symm
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => eG_mul h₀ * g * (eG_mul h₀)⁻¹) (1 : G)
            (eE_cle X₀)) :=
      congrArg (fun L => L X₀) h_total.mfderiv
    let v : E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => eG_mul h₀ * g * (eG_mul h₀)⁻¹) (1 : G))
      (eE_cle X₀)
    have hv_eq : eE_cle (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) (fun g₀ : G₀ => h₀ * g₀ * h₀⁻¹) (1 : G₀) X₀) = v := by
      calc eE_cle (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) (fun g₀ : G₀ => h₀ * g₀ * h₀⁻¹) (1 : G₀) X₀)
          = eE_cle (eE_cle.symm v) := congrArg eE_cle hval
        _ = v := eE_cle.apply_symm_apply v
    change eE_cle (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) (fun g₀ : G₀ => h₀ * g₀ * h₀⁻¹) (1 : G₀) X₀) ∈ 𝔪
    rw [hv_eq]
    exact hAd (eG_mul h₀) hh₀ (eE_cle X₀) hX₀
  have h_inj₀ : Function.Injective (fun X₀ : 𝔪₀ => (QuotientGroup.mk (expG₀ X₀.val) : G₀ ⧸ H₀)) := by
    intro X₀ Y₀ hXY
    have hdiv₀ : (expG₀ X₀.val)⁻¹ * expG₀ Y₀.val ∈ H₀ := (QuotientGroup.eq).mp hXY
    have hdiv : (expG (eE_cle X₀.val))⁻¹ * expG (eE_cle Y₀.val) ∈ H := by
      have hmap := hdiv₀
      change eG_mul ((eG_mul.symm (expG (eE_cle X₀.val)))⁻¹ *
        eG_mul.symm (expG (eE_cle Y₀.val))) ∈ H at hmap
      simpa [map_mul, map_inv] using hmap
    have heq : (⟨eE_cle X₀.val, X₀.2⟩ : 𝔪) = ⟨eE_cle Y₀.val, Y₀.2⟩ :=
      h_inj ((QuotientGroup.eq).mpr hdiv)
    exact Subtype.ext (eE_cle.injective (congrArg Subtype.val heq))
  have h_surj₀ := htype0 E₀ G₀ H₀ hH₀_closed expG₀ hexp₀ 𝔥₀ 𝔪₀ h𝔥₀ hcompl₀ hAd₀ h_inj₀
  intro y
  induction y using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨X₀, hX₀⟩ := h_surj₀ (QuotientGroup.mk (eG_mul.symm g))
    have hdiv₀ : (expG₀ X₀.val)⁻¹ * eG_mul.symm g ∈ H₀ := (QuotientGroup.eq).mp hX₀
    have hdiv : (expG (eE_cle X₀.val))⁻¹ * g ∈ H := by
      have hmap := hdiv₀
      change eG_mul ((eG_mul.symm (expG (eE_cle X₀.val)))⁻¹ * eG_mul.symm g) ∈ H at hmap
      simpa [map_mul, map_inv] using hmap
    exact ⟨⟨eE_cle X₀.val, X₀.2⟩, (QuotientGroup.eq).mpr hdiv⟩

/-! ### Reduction hypotheses (all monomorphic in Type 0) -/

/-- Continuity of the Lie exponential map from the one-parameter subgroup ray axioms. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (expG : E → G),
    (∀ X : E, (∀ s t : ℝ, expG ((s + t) • X) = expG (s • X) * expG (t • X)) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => expG (t • X)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight X)) →
    Continuous expG

/-- Openness of the image of an injective exponential chart for connected isotropy
(Cartan closed subgroup theorem + Brouwer invariance of domain). -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G), IsClosed (H : Set G) → ConnectedSpace H →
  ∀ (expG : E → G),
    (∀ X : E, (∀ s t : ℝ, expG ((s + t) • X) = expG (s • X) * expG (t • X)) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => expG (t • X)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight X)) →
  ∀ (𝔥 𝔪 : Submodule ℝ E),
    (∀ X : E, X ∈ 𝔥 ↔ ∀ t : ℝ, expG (t • X) ∈ H) →
    IsCompl 𝔥 𝔪 →
    (∀ h ∈ H, ∀ X ∈ 𝔪,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => h * g * h⁻¹) (1 : G) X ∈ 𝔪) →
    let σ : 𝔪 → G ⧸ H := fun X => QuotientGroup.mk (expG X.val)
    Function.Injective σ → IsOpen (Set.range σ)

/-- Sequential properness of an injective reductive exponential chart with connected isotropy:
every sequence in 𝔪 whose coset image converges in G ⧸ H is norm-bounded. -/
def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G), IsClosed (H : Set G) → ConnectedSpace H →
  ∀ (expG : E → G),
    (∀ X : E, (∀ s t : ℝ, expG ((s + t) • X) = expG (s • X) * expG (t • X)) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => expG (t • X)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight X)) →
  ∀ (𝔥 𝔪 : Submodule ℝ E),
    (∀ X : E, X ∈ 𝔥 ↔ ∀ t : ℝ, expG (t • X) ∈ H) →
    IsCompl 𝔥 𝔪 →
    (∀ h ∈ H, ∀ X ∈ 𝔪,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => h * g * h⁻¹) (1 : G) X ∈ 𝔪) →
    let σ : 𝔪 → G ⧸ H := fun X => QuotientGroup.mk (expG X.val)
    Function.Injective σ →
      ∀ (X : ℕ → 𝔪) (y : G ⧸ H),
        Tendsto (fun n => σ (X n)) atTop (𝓝 y) →
        ∃ R : ℝ, ∀ n : ℕ, ‖(X n : E)‖ ≤ R

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_309548_c2.main := by
  intro h1 h2 h3 E _ _ _ G _ _ _ _ _ _ _ H hH expG hexp 𝔥 𝔪 h𝔥 hcompl hAd σ h_inj
  refine transfer_to_type0 E G H hH expG hexp 𝔥 𝔪 h𝔥 hcompl hAd h_inj ?_
  intro E₀ _ _ _ G₀ _ _ _ _ _ _ _ H₀ hH₀ expG₀ hexp₀ 𝔥₀ 𝔪₀ h𝔥₀ hcompl₀ hAd₀ h_inj₀
  obtain ⟨H₁, -, hH₁_closed, hH₁_conn, h𝔥₁, hAd₁, h_inj₁, h_lift⟩ :=
    reduce_to_connected_isotropy H₀ hH₀ expG₀ hexp₀ 𝔥₀ 𝔪₀ h𝔥₀ hAd₀ h_inj₀
  have hcont_exp : Continuous expG₀ := h1 E₀ G₀ expG₀ hexp₀
  have hcont_σ : Continuous (fun X : 𝔪₀ => (QuotientGroup.mk (expG₀ X.val) : G₀ ⧸ H₁)) :=
    QuotientGroup.continuous_mk.comp (hcont_exp.comp continuous_subtype_val)
  have hopen : IsOpen (Set.range (fun X : 𝔪₀ => (QuotientGroup.mk (expG₀ X.val) : G₀ ⧸ H₁))) :=
    h2 E₀ G₀ H₁ hH₁_closed hH₁_conn expG₀ hexp₀ 𝔥₀ 𝔪₀ h𝔥₁ hcompl₀ hAd₁ h_inj₁
  have hproper := h3 E₀ G₀ H₁ hH₁_closed hH₁_conn expG₀ hexp₀ 𝔥₀ 𝔪₀ h𝔥₁ hcompl₀ hAd₁ h_inj₁
  have : IsTopologicalGroup G₀ := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E₀)) (n := ∞)
  have hclosed : IsClosed (Set.range (fun X : 𝔪₀ => (QuotientGroup.mk (expG₀ X.val) : G₀ ⧸ H₁))) :=
    isClosed_range_of_proper H₁ hH₁_closed 𝔪₀ _ hcont_σ hproper
  exact h_lift (surjective_of_clopen_range H₁ 𝔪₀ _ hopen hclosed)

end OMA.R_mo_309548_c2_R1
