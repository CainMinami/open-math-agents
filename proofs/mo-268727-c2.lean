import OMAStatements.S_mo_268727_c2

open Set TopologicalSpace Topology
open scoped Distributions BoundedContinuousFunction NNReal
open OMA.S_mo_268727_c2

namespace DistributionColimit

noncomputable section

/-! Hahn–Banach in a form that also works for maps with nontrivial kernel. -/

theorem factor_dominated {A B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (u : A →ₗ[ℝ] B) (p : Seminorm ℝ B)
    (f : A →ₗ[ℝ] ℝ) (h : ∀ a, |f a| ≤ p (u a)) :
    ∃ g : B →ₗ[ℝ] ℝ, (∀ a, g (u a) = f a) ∧ ∀ b, |g b| ≤ p b := by
  obtain ⟨s, hs⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
  have hr (y : LinearMap.range u) : u (s y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  obtain ⟨g, hg, hgp⟩ := Module.Dual.exists_extension_of_le_seminorm_real
    (LinearMap.range u) (f.comp s) (p := p) (by
      intro y
      exact (le_abs_self _).trans ((h (s y)).trans_eq (congrArg p (hr y))))
  refine ⟨g, fun a => ?_, hgp⟩
  let y := u.rangeRestrict a
  have hy : u (s y) = u a := hr y
  have hz := h (s y - a)
  rw [map_sub, map_sub, hy, sub_self, map_zero, abs_nonpos_iff, sub_eq_zero] at hz
  exact (hg y).trans hz

section Mackey

variable {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- Seminorms whose dominated forms, at every scale, come from the predual. -/
def admissible (p : Seminorm ℝ (X →L[ℝ] ℝ)) : Prop :=
  ∀ (c : ℝ≥0) (f : (X →L[ℝ] ℝ) →ₗ[ℝ] ℝ), (∀ T, |f T| ≤ (c • p) T) →
    ∃ x : X, ∀ T, f T = T x

theorem admissible_sup {p q : Seminorm ℝ (X →L[ℝ] ℝ)}
    (hp : admissible p) (hq : admissible q) : admissible (p ⊔ q) := by
  intro c f hf
  let D := X →L[ℝ] ℝ
  let d : D →ₗ[ℝ] D × D := LinearMap.id.prod LinearMap.id
  let r := (c • p).comp (LinearMap.fst ℝ D D) ⊔ (c • q).comp (LinearMap.snd ℝ D D)
  obtain ⟨g, hg, hgr⟩ := factor_dominated d r f (by
    intro T
    have h := hf T
    change |f T| ≤ ((c : ℝ) * (p T ⊔ q T)) at h
    change |f T| ≤ (c : ℝ) * p T ⊔ (c : ℝ) * q T
    exact h.trans_eq (mul_max_of_nonneg (p T) (q T) c.2))
  obtain ⟨x, hx⟩ := hp c (g.comp (LinearMap.inl ℝ D D)) (by
    intro T
    change |g (T, 0)| ≤ (c • p) T
    apply (hgr _).trans
    change (c • p) T ⊔ (c • q) 0 ≤ _
    rw [map_zero]
    exact sup_le le_rfl (apply_nonneg _ _))
  obtain ⟨y, hy⟩ := hq c (g.comp (LinearMap.inr ℝ D D)) (by
    intro T
    change |g (0, T)| ≤ (c • q) T
    apply (hgr _).trans
    change (c • p) 0 ⊔ (c • q) T ≤ _
    rw [map_zero]
    exact sup_le (apply_nonneg _ _) le_rfl)
  refine ⟨x + y, fun T => ?_⟩
  rw [map_add, ← hx, ← hy, ← hg]
  change g (T, T) = g (T, 0) + g (0, T)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

def family (X : Type) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :
    SeminormFamily ℝ (X →L[ℝ] ℝ) {p : Seminorm ℝ (X →L[ℝ] ℝ) // admissible p} :=
  fun p => p.1

theorem admissible_finset (s : Finset {p : Seminorm ℝ (X →L[ℝ] ℝ) // admissible p}) :
    admissible (s.sup (family X)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    intro c f hf
    refine ⟨0, fun T => ?_⟩
    rw [map_zero]
    have h := hf T
    change |f T| ≤ (c : ℝ) * 0 at h
    simpa using h
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    exact admissible_sup a.2 ih

abbrev generated (X : Type) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :=
  (family X).moduleFilterBasis.topology

/-- A linear map into a locally convex space is continuous for the generated
topology if every continuous scalar component is an evaluation. -/
theorem continuous_generated {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
    (u : (X →L[ℝ] ℝ) →ₗ[ℝ] W)
    (hu : ∀ g : W →L[ℝ] ℝ, ∃ x : X, ∀ T, g (u T) = T x) :
    Continuous[generated X, inferInstance] u := by
  let : TopologicalSpace (X →L[ℝ] ℝ) := generated X
  have hX : WithSeminorms (family X) := ⟨rfl⟩
  have : IsTopologicalAddGroup (X →L[ℝ] ℝ) := hX.topologicalAddGroup
  refine (PolynormableSpace.withSeminorms ℝ W).continuous_of_continuous_comp u ?_
  rintro ⟨p, hp⟩
  suffices h : admissible (p.comp u) from hX.continuous_seminorm ⟨_, h⟩
  intro c f hf
  obtain ⟨g, hg, hgp⟩ := factor_dominated u (c • p) f hf
  have hgc : Continuous g := by
    apply (PolynormableSpace.withSeminorms ℝ W).continuous_real_rng
    refine ⟨{⟨p, hp⟩}, c, fun w => ?_⟩
    rw [Finset.sup_singleton]
    exact (le_abs_self _).trans (hgp w)
  obtain ⟨x, hx⟩ := hu ⟨g, hgc⟩
  exact ⟨x, fun T => (hg T).symm.trans (hx T)⟩

theorem generated_compatible : Compatible X (generated X) := by
  let : TopologicalSpace (X →L[ℝ] ℝ) := generated X
  have hX : WithSeminorms (family X) := ⟨rfl⟩
  refine ⟨hX.topologicalAddGroup, hX.continuousSMul, hX.toLocallyConvexSpace, fun f => ?_⟩
  constructor
  · intro hf
    obtain ⟨s, c, -, h⟩ := Seminorm.bound_of_continuous hX f.toSeminorm hf.norm
    exact admissible_finset s c f (fun T => h T)
  · rintro ⟨x, hx⟩
    apply continuous_generated
    intro g
    refine ⟨g 1 • x, fun T => ?_⟩
    rw [hx, map_smul, smul_eq_mul, mul_comm]
    simpa only [smul_eq_mul, mul_one] using (map_smul g (T x) (1 : ℝ))

/-- This verifies that the seminorm construction gives precisely the finest
compatible locally convex topology, in particular that the infimum is compatible. -/
theorem mackey_eq : mackey X = generated X := by
  unfold mackey
  refine le_antisymm ?_ ?_
  · apply sInf_le
    exact generated_compatible
  apply le_sInf
  intro t ht
  let : TopologicalSpace (X →L[ℝ] ℝ) := t
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (show Compatible X t from ht)
  apply continuous_id_iff_le.mp
  exact continuous_generated (X := X) (W := X →L[ℝ] ℝ) LinearMap.id
    (fun g => (h₄ g.toLinearMap).mp g.continuous)

theorem mackey_compatible : Compatible X (mackey X) := by
  rw [mackey_eq]
  exact generated_compatible

theorem continuous_mackey {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
    (u : (X →L[ℝ] ℝ) →ₗ[ℝ] W)
    (hu : ∀ g : W →L[ℝ] ℝ, ∃ x : X, ∀ T, g (u T) = T x) :
    Continuous[mackey X, inferInstance] u := by
  rw [mackey_eq]
  exact continuous_generated u hu

theorem transpose_continuous {Y : Type} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (i : Y →L[ℝ] X) :
    Continuous[mackey X, mackey Y] (i.precomp ℝ).toLinearMap := by
  let : TopologicalSpace (Y →L[ℝ] ℝ) := mackey Y
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mackey_compatible (X := Y)
  apply continuous_mackey
  intro g
  obtain ⟨y, hy⟩ := (h₄ g.toLinearMap).mp g.continuous
  exact ⟨i y, fun T => hy (T.comp i)⟩

end Mackey

section TestFunctions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens E} {K : Compacts E}

/-- The bounded derivative of order n, computed using the function's own support. -/
def jetValue (n : ℕ) (f : 𝓓(Ω, ℝ)) : E →ᵇ (E [×n]→L[ℝ] ℝ) :=
  ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ n
    (ContDiffMapSupportedIn.of_support_subset
      (K := ⟨tsupport f, f.hasCompactSupport⟩) f.contDiff subset_closure)

theorem jetValue_ofSupportedIn (n : ℕ) (h : (K : Set E) ⊆ Ω) (f : 𝓓_{K}(E, ℝ)) :
    jetValue n (TestFunction.ofSupportedIn h f) =
      ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ n f := by
  apply DFunLike.coe_injective
  unfold jetValue
  rw [ContDiffMapSupportedIn.structureMapCLM_top_apply,
    ContDiffMapSupportedIn.structureMapCLM_top_apply]
  rfl

/-- Assemble compatible maps on the compact stages into a normed target. -/
def assemble {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (u : 𝓓(Ω, ℝ) → G)
    (v : ∀ L : Compacts E, 𝓓_{L}(E, ℝ) →L[ℝ] G)
    (hv : ∀ (L : Compacts E) (h : (L : Set E) ⊆ Ω) (f : 𝓓_{L}(E, ℝ)),
      u (TestFunction.ofSupportedIn h f) = v L f) :
    𝓓(Ω, ℝ) →L[ℝ] G :=
  TestFunction.limitCLM ℝ u (fun L _ => v L) hv

/-- Each derivative map into bounded continuous functions is continuous on
the LF space, since on each compact stage it is a structure map. -/
def jet (Ω : Opens E) (n : ℕ) : 𝓓(Ω, ℝ) →L[ℝ] E →ᵇ (E [×n]→L[ℝ] ℝ) :=
  assemble (Ω := Ω) (G := E →ᵇ (E [×n]→L[ℝ] ℝ)) (jetValue n)
    (fun _ => ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ n)
    (fun _ h => jetValue_ofSupportedIn n h)

theorem inducing_inclusion (h : (K : Set E) ⊆ Ω) :
    IsInducing (TestFunction.ofSupportedInCLM ℝ h : 𝓓_{K}(E, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) := by
  let i : 𝓓_{K}(E, ℝ) →L[ℝ] 𝓓(Ω, ℝ) := TestFunction.ofSupportedInCLM ℝ h
  let j := ContinuousLinearMap.pi (jet Ω)
  have he : j ∘ i = ⇑(ContinuousLinearMap.pi
      (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ (K := K) (F := ℝ))) := by
    funext f n
    exact jetValue_ofSupportedIn n h f
  apply IsInducing.of_comp i.continuous j.continuous
  rw [he]
  exact (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ).isEmbedding.isInducing

/-- Hahn–Banach now gives surjectivity of restriction to the compact stage. -/
theorem restriction_surjective (U : Neighborhood K) : Function.Surjective (restriction U) := by
  intro T
  let i : 𝓓_{K}(E, ℝ) →L[ℝ] tests U := TestFunction.ofSupportedInCLM ℝ (OrderDual.ofDual U).2
  obtain ⟨p, hp, h⟩ := Seminorm.exists_le_comp_of_isInducing
    (f := i.toLinearMap) (p := T.toLinearMap.toSeminorm) T.continuous.norm
    (inducing_inclusion (OrderDual.ofDual U).2)
  obtain ⟨g, hg, hgp⟩ := factor_dominated i.toLinearMap p T.toLinearMap (fun x => h x)
  have hgc : Continuous g := by
    apply (PolynormableSpace.withSeminorms ℝ (tests U)).continuous_real_rng
    refine ⟨{⟨p, hp⟩}, 1, fun w => ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact (le_abs_self _).trans (hgp w)
  refine ⟨⟨g, hgc⟩, ?_⟩
  exact ContinuousLinearMap.ext hg

theorem mono_coe (U V : Neighborhood K) (h : U ≤ V) (f : tests V) :
    ⇑(TestFunction.monoCLM ℝ f : tests U) = (f : E → ℝ) := by
  have h' : (OrderDual.ofDual V).1 ≤ (OrderDual.ofDual U).1 := h
  rw [TestFunction.monoCLM_apply, if_pos ⟨le_rfl, h'⟩]

theorem restriction_transition (U V : Neighborhood K) (h : U ≤ V) (T : onOpen U) :
    restriction V (transition U V h T) = restriction U T := by
  apply ContinuousLinearMap.ext
  intro f
  change T (TestFunction.monoCLM ℝ (TestFunction.ofSupportedIn (OrderDual.ofDual V).2 f)) =
    T (TestFunction.ofSupportedIn (OrderDual.ofDual U).2 f)
  apply congrArg T
  apply DFunLike.coe_injective
  exact mono_coe U V h _

def whole (K : Compacts E) : Neighborhood K :=
  OrderDual.toDual ⟨⊤, fun _ _ => Set.mem_univ _⟩

omit [NormedSpace ℝ E] in
theorem whole_le (U : Neighborhood K) : whole K ≤ U :=
  show (OrderDual.ofDual U).1 ≤ (⊤ : Opens E) from le_top

/-- A compatible family of scalar-valued maps is given by one test function
supported in K. Removing any point outside K gives a neighborhood on which
the common function has to vanish at that point. -/
theorem common_test (f : ∀ U : Neighborhood K, tests U)
    (hf : ∀ (U V : Neighborhood K) (h : U ≤ V) (T : onOpen U),
      transition U V h T (f V) = T (f U)) :
    ∃ φ : 𝓓_{K}(E, ℝ), ∀ (U : Neighborhood K) (T : onOpen U),
      T (f U) = restriction U T φ := by
  have he (U : Neighborhood K) : (f U : E → ℝ) = (f (whole K) : E → ℝ) := by
    have hm : (TestFunction.monoCLM ℝ (f U) : tests (whole K)) = f (whole K) :=
      (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr (hf _ _ (whole_le U))
    exact (mono_coe _ U (whole_le U) (f U)).symm.trans (congrArg (fun g : tests (whole K) =>
      (g : E → ℝ)) hm)
  have hs : Function.support (f (whole K)) ⊆ (K : Set E) := by
    intro x hx
    by_contra hxK
    let U : Neighborhood K := OrderDual.toDual
      ⟨⟨{x}ᶜ, isOpen_compl_singleton⟩, fun y hy hyx => hxK ((show y = x from hyx) ▸ hy)⟩
    have hmem : x ∈ Function.support (f U) := by
      rw [he U]
      exact hx
    have hn : x ∈ ({x}ᶜ : Set E) := (f U).tsupport_subset (subset_closure hmem)
    exact hn rfl
  refine ⟨.of_support_subset (f (whole K)).contDiff hs, fun U T => ?_⟩
  apply congrArg T
  apply DFunLike.coe_injective
  exact he U

end TestFunctions

section Descent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Compacts E}
  {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- Apply a continuous linear form to the cocone, then use compatibility of
the Mackey topology to recover a test function on each neighborhood. -/
theorem scalar_descent (F : ∀ U : Neighborhood K, onOpen U →ₗ[ℝ] W)
    (hc : ∀ U, Continuous[mackey (tests U), inferInstance] (F U))
    (hf : ∀ U V (h : U ≤ V) (T : onOpen U), F V (transition U V h T) = F U T)
    (g : W →L[ℝ] ℝ) :
    ∃ φ : 𝓓_{K}(E, ℝ), ∀ (U : Neighborhood K) (T : onOpen U), g (F U T) = restriction U T φ := by
  have hr (U : Neighborhood K) : ∃ f : tests U, ∀ T : onOpen U, g (F U T) = T f := by
    let : TopologicalSpace (onOpen U) := mackey (tests U)
    exact ((mackey_compatible (X := tests U)).2.2.2 (g.toLinearMap.comp (F U))).mp
      (g.continuous.comp (hc U))
  choose f h using hr
  have hcomp (U V : Neighborhood K) (huv : U ≤ V) (T : onOpen U) :
      transition U V huv T (f V) = T (f U) := by
    rw [← h V, ← h U, hf U V huv]
  obtain ⟨φ, hφ⟩ := common_test f hcomp
  exact ⟨φ, fun U T => (h U T).trans (hφ U T)⟩

end Descent

end

end DistributionColimit

open DistributionColimit

theorem OMA.solution : type_of% @OMA.S_mo_268727_c2.main := by
  intro E _ _ _ K
  refine ⟨fun U V _ => transpose_continuous (TestFunction.monoCLM ℝ :
      tests V →L[ℝ] tests U),
    fun U => transpose_continuous (TestFunction.ofSupportedInCLM ℝ (OrderDual.ofDual U).2 :
      𝓓_{K}(E, ℝ) →L[ℝ] tests U),
    restriction_transition, ?_⟩
  intro W _ _ _ _ _ _ _ F hc hf
  let U₀ := whole K
  obtain ⟨s, hs⟩ := (restriction U₀).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (restriction_surjective U₀))
  have hsec (S : onCompact K) : restriction U₀ (s S) = S := LinearMap.congr_fun hs S
  let L := (F U₀).comp s
  have hl (g : W →L[ℝ] ℝ) : ∃ φ : 𝓓_{K}(E, ℝ), ∀ S : onCompact K, g (L S) = S φ := by
    obtain ⟨φ, hφ⟩ := scalar_descent F hc hf g
    refine ⟨φ, fun S => ?_⟩
    change g (F U₀ (s S)) = S φ
    rw [hφ, hsec]
  have hfac (U : Neighborhood K) (T : onOpen U) : L (restriction U T) = F U T := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro g
    obtain ⟨φ, hφ⟩ := scalar_descent F hc hf g
    change g (F U₀ (s (restriction U T))) = g (F U T)
    rw [hφ, hsec, hφ]
  refine ⟨L, ⟨continuous_mackey L hl, hfac⟩, ?_⟩
  rintro M ⟨_, hM⟩
  apply LinearMap.ext
  intro S
  obtain ⟨T, rfl⟩ := restriction_surjective U₀ S
  exact (hM U₀ T).trans (hfac U₀ T).symm
