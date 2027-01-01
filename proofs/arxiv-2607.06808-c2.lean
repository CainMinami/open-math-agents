import OMAStatements.S_arxiv_2607_06808_c2
import Mathlib

/-
Idea. A closed ideal Z consists of all functions vanishing on its zero set F (interpolate exactly on finite sets).
If the quotient is metrisable, a countable base at 0 involves only countably many points, so F is countable. An
infinite countable compact Hausdorff space is metrisable, so it has a non-trivial convergent sequence; if F is finite
the quotient is finite dimensional. Conversely, for a convergent sequence with its limit F, the quotient by the
functions vanishing on F embeds in ℝ^F, and F is countable and infinite.
-/

namespace P260706808
open OMA.S_arxiv_2607_06808_c2 Filter Topology TopologicalSpace

variable {X : Type} [TopologicalSpace X]

private lemma bump [CompactSpace X] [T2Space X] (S : Set X) (hS : IsClosed S) (a : X) (ha : a ∉ S) :
    ∃ b : Cp X, b.1 a = 1 ∧ ∀ x ∈ S, b.1 x = 0 := by
  obtain ⟨f, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed hS isClosed_singleton
    (Set.disjoint_singleton_right.2 ha)
  exact ⟨⟨f, f.continuous⟩, h1 rfl, fun x hx => h0 hx⟩

private lemma interp [CompactSpace X] [T2Space X] (Z : Submodule ℝ (Cp X)) (hZ : IsClosedIdeal Z)
    (A : Finset X) (v : X → ℝ) (h : ∀ a ∈ A, v a ≠ 0 → ∃ z ∈ Z, z.1 a ≠ 0) :
    ∃ z ∈ Z, ∀ a ∈ A, z.1 a = v a := by
  classical
  have W : ∀ a ∈ A, ∃ w ∈ Z, w.1 a = v a ∧ ∀ b ∈ A, b ≠ a → w.1 b = 0 := by
    intro a ha
    by_cases h0 : v a = 0
    · exact ⟨0, Z.zero_mem, h0.symm, fun _ _ _ => rfl⟩
    obtain ⟨z, hz, hza⟩ := h a ha h0
    obtain ⟨b, hb1, hb0⟩ := bump ((A.erase a : Finset X) : Set X) (A.erase a).finite_toSet.isClosed a
      (by simp)
    refine ⟨(v a / z.1 a) • ⟨fun x => b.1 x * z.1 x, Continuous.mul b.2 z.2⟩,
      Z.smul_mem _ (hZ.2 z hz b _ fun _ => rfl), ?_, ?_⟩
    · change (v a / z.1 a) * (b.1 a * z.1 a) = v a
      rw [hb1]; field_simp
    · intro c hc hne
      change (v a / z.1 a) * (b.1 c * z.1 c) = 0
      rw [hb0 c (by simp [hc, hne])]; ring
  choose! w hw hw1 hw2 using W
  refine ⟨∑ a ∈ A, w a, Z.sum_mem fun a ha => hw a ha, fun a ha => ?_⟩
  have : (∑ c ∈ A, w c).1 a = ∑ c ∈ A, (w c).1 a := by
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
  rw [this, Finset.sum_eq_single a (fun c hc hne => hw2 c hc a ha (Ne.symm hne))
    (fun h => absurd ha h)]
  exact hw1 a ha

private lemma nb {U : Set (Cp X)} {f : Cp X} (hU : U ∈ 𝓝 f) :
    ∃ A : Finset X, ∃ t : X → Set ℝ, (∀ a, t a ∈ 𝓝 (f.1 a)) ∧
      ∀ g : Cp X, (∀ a ∈ A, g.1 a ∈ t a) → g ∈ U := by
  rw [nhds_subtype_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, mem_pi'] at hV
  obtain ⟨A, t, ht, h⟩ := hV
  exact ⟨A, t, ht, fun g hg => hVU (h fun a ha => hg a ha)⟩

private lemma evc (x : X) : Continuous (fun f : Cp X => f.1 x) :=
  (continuous_apply x).comp continuous_subtype_val

/-- common zeros -/
private def zer (Z : Submodule ℝ (Cp X)) : Set X := {x | ∀ f ∈ Z, f.1 x = 0}

private lemma memZ [CompactSpace X] [T2Space X] (Z : Submodule ℝ (Cp X)) (hZ : IsClosedIdeal Z)
    (f : Cp X) (hf : ∀ x ∈ zer Z, f.1 x = 0) : f ∈ Z := by
  have : f ∈ closure (Z : Set (Cp X)) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨A, t, ht, h⟩ := nb hU
    obtain ⟨z, hz, hz2⟩ := interp Z hZ A f.1 (by
      intro a _ h0
      by_contra hc
      push Not at hc
      exact h0 (hf a hc))
    exact ⟨z, h z fun a ha => by rw [hz2 a ha]; exact mem_of_mem_nhds (ht a), hz⟩
  rwa [hZ.1.closure_eq] at this

private def res (F : Set X) : Cp X →ₗ[ℝ] (F → ℝ) where
  toFun f x := f.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def resQ (Z : Submodule ℝ (Cp X)) : (Cp X ⧸ Z) →ₗ[ℝ] (zer Z → ℝ) :=
  Z.liftQ (res (zer Z)) (fun f hf => by
    rw [LinearMap.mem_ker]; funext x; exact x.2 f hf)

private lemma resQ_mk (Z : Submodule ℝ (Cp X)) (f : Cp X) (x : zer Z) :
    resQ Z (Z.mkQ f) x = f.1 x := rfl

private lemma resQ_cont (Z : Submodule ℝ (Cp X)) : Continuous (resQ Z) := by
  rw [Z.isQuotientMap_mkQ.continuous_iff]
  exact continuous_pi fun x => evc x.1

private lemma resQ_inj [CompactSpace X] [T2Space X] (Z : Submodule ℝ (Cp X)) (hZ : IsClosedIdeal Z) :
    Function.Injective (resQ Z) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨f, rfl⟩ := Z.mkQ_surjective q
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact memZ Z hZ f fun x hx => congrFun hq ⟨x, hx⟩

private lemma zer_closed (Z : Submodule ℝ (Cp X)) : IsClosed (zer Z) := by
  have : zer Z = ⋂ f ∈ Z, {x | f.1 x = 0} := by ext x; simp [zer]
  rw [this]
  exact isClosed_biInter fun f _ => isClosed_eq f.2 continuous_const

private lemma zer_count [CompactSpace X] [T2Space X] (Z : Submodule ℝ (Cp X))
    [MetrizableSpace (Cp X ⧸ Z)] : (zer Z).Countable := by
  obtain ⟨U, hU⟩ := (𝓝 (0 : Cp X ⧸ Z)).exists_antitone_basis
  have h1 : ∀ n, Z.mkQ ⁻¹' (U n) ∈ 𝓝 (0 : Cp X) := fun n =>
    Z.continuous_mkQ.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU.1.mem_of_mem trivial)
  choose A t ht h using fun n => nb (h1 n)
  refine (Set.countable_iUnion fun n => (A n).countable_toSet).mono ?_
  intro x hx
  by_contra hc
  have hc' : ∀ n, x ∉ A n := by simpa using hc
  have hW : {q | |resQ Z q ⟨x, hx⟩| < 1} ∈ 𝓝 (0 : Cp X ⧸ Z) := by
    have hcont : Continuous fun q => |resQ Z q ⟨x, hx⟩| :=
      ((continuous_apply _).comp (resQ_cont Z)).abs
    exact (isOpen_lt hcont continuous_const).mem_nhds (by simp)
  obtain ⟨n, _, hn⟩ := hU.1.mem_iff.1 hW
  obtain ⟨b, hb1, hb0⟩ := bump (A n : Set X) (A n).finite_toSet.isClosed x (by simpa using hc' n)
  have := hn (h n b fun a ha => by rw [hb0 a ha]; exact mem_of_mem_nhds (ht n a))
  simp only [Set.mem_setOf_eq] at this
  rw [resQ_mk] at this
  simp [hb1] at this

private lemma seqOf [T2Space X] [CompactSpace X] [Countable X] [Infinite X] :
    ∃ (u : ℕ → X) (x : X), Function.Injective u ∧ Tendsto u atTop (𝓝 x) := by
  classical
  have H : ∀ p : X × X, ∃ b : Cp X, p.1 ≠ p.2 → b.1 p.1 = 1 ∧ b.1 p.2 = 0 := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨0, fun h => absurd hp h⟩
    · obtain ⟨b, h1, h0⟩ := bump {p.2} isClosed_singleton p.1 hp
      exact ⟨b, fun _ => ⟨h1, h0 _ rfl⟩⟩
  choose b hb using H
  have hc : Continuous fun (x : X) (p : X × X) => (b p).1 x := continuous_pi fun p => (b p).2
  have hi : Function.Injective fun (x : X) (p : X × X) => (b p).1 x := by
    intro x y hxy
    by_contra hne
    have h1 := congrFun hxy (x, y)
    have h2 := hb (x, y) hne
    simp only at h1 h2
    rw [h2.1, h2.2] at h1
    exact one_ne_zero h1
  haveI : MetrizableSpace X := (hc.isClosedEmbedding hi).isEmbedding.metrizableSpace
  let f := Infinite.natEmbedding X
  obtain ⟨a, _, φ, hφ, ht⟩ :=
    isCompact_univ.isSeqCompact (x := (f : ℕ → X)) (fun _ => Set.mem_univ _)
  exact ⟨_, a, f.injective.comp hφ.injective, ht⟩

private def van (F : Set X) : Submodule ℝ (Cp X) where
  carrier := {f | ∀ x ∈ F, f.1 x = 0}
  add_mem' := fun {f g} hf hg x hx => by
    change f.1 x + g.1 x = 0
    rw [hf x hx, hg x hx, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c f hf x hx => by
    change c * f.1 x = 0
    rw [hf x hx, mul_zero]

private lemma van_ideal (F : Set X) : IsClosedIdeal (van F) := by
  refine ⟨?_, ?_⟩
  · have : ((van F : Submodule ℝ (Cp X)) : Set (Cp X)) = ⋂ x ∈ F, {f | f.1 x = 0} := by
      ext f; simp [van]
    rw [this]
    exact isClosed_biInter fun x _ => isClosed_eq (evc x) continuous_const
  · intro f hf g h hh x hx
    rw [hh, hf x hx, mul_zero]

private lemma zer_van [CompactSpace X] [T2Space X] (F : Set X) (hF : IsClosed F) : zer (van F) = F := by
  ext x
  constructor
  · intro hx
    by_contra hc
    obtain ⟨b, h1, h0⟩ := bump F hF x hc
    exact one_ne_zero (h1.symm.trans (hx b h0))
  · intro hx f hf; exact hf x hx

private lemma metr [CompactSpace X] [T2Space X] (Z : Submodule ℝ (Cp X)) (hZ : IsClosedIdeal Z)
    (hc : (zer Z).Countable) : MetrizableSpace (Cp X ⧸ Z) := by
  classical
  haveI := hc.to_subtype
  have hind : IsInducing (resQ Z) := by
    rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
    refine le_antisymm ?_ ?_
    · rw [← map_le_iff_le_comap]
      have := (resQ_cont Z).tendsto 0
      rwa [map_zero] at this
    · intro U hU
      have h1 : Z.mkQ ⁻¹' U ∈ 𝓝 (0 : Cp X) :=
        Z.continuous_mkQ.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU)
      obtain ⟨A, t, ht, h⟩ := nb h1
      refine ⟨{g | ∀ a ∈ A, ∀ hx : a ∈ zer Z, g ⟨a, hx⟩ ∈ t a}, ?_, ?_⟩
      · change ∀ᶠ g : zer Z → ℝ in 𝓝 0, ∀ a ∈ A, ∀ hx : a ∈ zer Z, g ⟨a, hx⟩ ∈ t a
        rw [Filter.eventually_all_finset]
        intro a _
        by_cases hx : a ∈ zer Z
        · have := (continuous_apply (⟨a, hx⟩ : zer Z)).tendsto (0 : zer Z → ℝ)
          filter_upwards [this (ht a)] with g hg _ using hg
        · exact Filter.Eventually.of_forall fun g h => absurd h hx
      · intro q hq
        obtain ⟨f, rfl⟩ := Z.mkQ_surjective q
        obtain ⟨z, hz, hz2⟩ := interp Z hZ A (fun a => if a ∈ zer Z then 0 else f.1 a) (by
          intro a _ h0
          by_contra hc
          push Not at hc
          have : a ∈ zer Z := hc
          simp [this] at h0)
        have e : Z.mkQ f = Z.mkQ (f - z) := by
          rw [map_sub]
          have : Z.mkQ z = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hz
          rw [this, sub_zero]
        rw [e]
        apply h
        intro a ha
        change f.1 a - z.1 a ∈ t a
        rw [hz2 a ha]
        by_cases hx : a ∈ zer Z
        · rw [if_pos hx, sub_zero]; exact hq a ha hx
        · rw [if_neg hx, sub_self]; exact mem_of_mem_nhds (ht a)
  exact (IsEmbedding.mk hind (resQ_inj Z hZ)).metrizableSpace

private lemma infd [CompactSpace X] [T2Space X] (Z : Submodule ℝ (Cp X)) (h : (zer Z).Infinite) :
    ¬ FiniteDimensional ℝ (Cp X ⧸ Z) := by
  classical
  intro hf
  obtain ⟨A, hA, hc⟩ := h.exists_subset_card_eq (Module.finrank ℝ (Cp X ⧸ Z) + 1)
  let ψ : (Cp X ⧸ Z) →ₗ[ℝ] (A → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (fun a : A => (⟨a.1, hA a.2⟩ : zer Z))).comp (resQ Z)
  have hs : Function.Surjective ψ := by
    intro v
    obtain ⟨z, _, hz⟩ := interp (X := X) ⊤ ⟨isClosed_univ, fun _ _ _ _ _ => trivial⟩ A
      (fun x => if h : x ∈ A then v ⟨x, h⟩ else 0) (fun a _ _ =>
        ⟨⟨fun _ => 1, continuous_const⟩, trivial, one_ne_zero⟩)
    refine ⟨Z.mkQ z, ?_⟩
    funext a
    change z.1 a.1 = v a
    rw [hz _ a.2, dif_pos a.2]
  have := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hc] at this
  omega

end P260706808

open P260706808 OMA.S_arxiv_2607_06808_c2 Filter Topology TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06808_c2.main := by
  intro X _ _ _
  constructor
  · rintro ⟨Z, hZ, hm, hd⟩
    have hc := zer_count Z
    have hi : (zer Z).Infinite := by
      intro hf
      haveI := hf.to_subtype
      exact hd (Module.Finite.of_injective (resQ Z) (resQ_inj Z hZ))
    haveI := hc.to_subtype
    haveI := hi.to_subtype
    haveI := isCompact_iff_compactSpace.1 (zer_closed Z).isCompact
    obtain ⟨u, x, hu, ht⟩ := seqOf (X := zer Z)
    exact ⟨_, x, Subtype.val_injective.comp hu, (continuous_subtype_val.tendsto x).comp ht⟩
  · rintro ⟨u, x, hu, ht⟩
    have hF : IsClosed (insert x (Set.range u)) := ht.isCompact_insert_range.isClosed
    have hz := zer_van _ hF
    refine ⟨van (insert x (Set.range u)), van_ideal _, metr _ (van_ideal _) ?_, infd _ ?_⟩
    · rw [hz]; exact (Set.countable_range u).insert x
    · rw [hz]; exact (Set.infinite_range_of_injective hu).mono (Set.subset_insert _ _)
