import OMAStatements.S_mo_234778_c2
import Mathlib

namespace Blur234778

open scoped Manifold ContDiff Topology
open TopologicalSpace

/-- Averaging locally constant choices with a partition of unity. -/
lemma key {E H M F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : M → F) (K : ι → Set M)
    (hlf : LocallyFinite K) (hcl : ∀ i, IsClosed (K i)) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧
      ∀ (i : ι) (C : Set F), Convex ℝ C → (∀ x ∈ K i, e x ∈ C) →
        ∀ x ∈ K i, ∀ᶠ y in 𝓝 x, g y ∈ C := by
  let U : M → Set M := fun x => ⋂ (i) (_ : x ∉ K i), (K i)ᶜ
  have hU : ∀ x, IsOpen (U x) := fun x => by
    have := hlf.iInter_compl_mem_nhds hcl
    have h2 : U x = (⋃ i : {i // x ∉ K i}, K i.1)ᶜ := by
      ext y; simp [U]
    rw [h2]
    exact ((hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun i => hcl _).isOpen_compl
  have hxU : ∀ x, x ∈ U x := fun x => by simp [U]
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (s := Set.univ) isClosed_univ U hU
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  refine ⟨fun y => ∑ᶠ j, f j y • e j, f.contMDiff_finsum_smul fun j x _ => contMDiffAt_const, ?_⟩
  intro i C hC hKC x hx
  filter_upwards [f.eventually_finsupport_subset x] with y hy
  refine f.finsum_smul_mem_convex (g := fun j _ => e j) (Set.mem_univ y) (fun j hj => ?_) hC
  have h1 : j ∈ f.fintsupport x := hy (by simpa using hj)
  have h2 : x ∈ U j := hf j ((f.mem_fintsupport_iff x j).1 h1)
  apply hKC
  by_contra hji
  simp only [U, Set.mem_iInter] at h2
  exact h2 i hji hx

lemma st_mem (t : ℝ) : 0 ≤ Real.smoothTransition t ∧ Real.smoothTransition t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

lemma nbhd {M ι : Type} [TopologicalSpace M] (K : ι → Set M) (φ : M → M)
    (h : ∀ i, ∀ x ∈ K i, ∀ᶠ y in 𝓝 x, φ y ∈ K i) (i : ι) :
    ∃ U : Set M, IsOpen U ∧ K i ⊆ U ∧ Set.MapsTo φ U (K i) :=
  ⟨interior {y | φ y ∈ K i}, isOpen_interior, fun x hx => mem_interior_iff_mem_nhds.2 (h i x hx),
    fun y hy => (interior_subset hy : y ∈ {y | φ y ∈ K i})⟩

/-- The straight homotopy towards `g`, with a smooth time change. -/
noncomputable def lin {M F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (e g : M → F)
    (p : ℝ × M) : F :=
  (1 - Real.smoothTransition p.1) • e p.2 + Real.smoothTransition p.1 • g p.2

lemma lin_smooth {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e g : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) ∞ e) (hg : ContMDiff I 𝓘(ℝ, F) ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞ (lin e g) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Real.smoothTransition p.1) :=
    (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst
  exact ((contMDiff_const.sub hs).smul (he.comp contMDiff_snd)).add
    (hs.smul (hg.comp contMDiff_snd))

lemma lin_mem {M F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {e g : M → F}
    {C : Set F} (hC : Convex ℝ C) {x : M} (h1 : e x ∈ C) (h2 : g x ∈ C) (t : ℝ) :
    lin e g (t, x) ∈ C :=
  hC h1 h2 (by linarith [(st_mem t).2]) (st_mem t).1 (by ring)

theorem flat (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Opens E) (K : ι → Set W)
    (hlf : LocallyFinite K) (hcl : ∀ i, IsClosed (K i)) (hun : (⋃ i, K i) = Set.univ)
    (hco : ∀ i, Convex ℝ (Subtype.val '' K i)) :
    ∃ h : ℝ × W → W, OMA.S_mo_234778_c2.IsBlurring 𝓘(ℝ, E) K h := by
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  obtain ⟨g, hg, hgK⟩ := key 𝓘(ℝ, E) (Subtype.val : W → E) K hlf hcl
  have hgi : ∀ i, ∀ x ∈ K i, ∀ᶠ y in 𝓝 x, g y ∈ Subtype.val '' K i := fun i x hx =>
    hgK i _ (hco i) (fun y hy => ⟨y, hy, rfl⟩) x hx
  have hmem : ∀ i, ∀ x ∈ K i, ∀ t, lin Subtype.val g (t, x) ∈ Subtype.val '' K i :=
    fun i x hx t => lin_mem (hco i) ⟨x, hx, rfl⟩ (hgi i x hx).self_of_nhds t
  have hW : ∀ p : ℝ × W, lin Subtype.val g p ∈ W := by
    rintro ⟨t, x⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hun ▸ Set.mem_univ x)
    obtain ⟨y, -, hy⟩ := hmem i x hi t
    rw [← hy]; exact y.2
  have back : ∀ i (z : W), (z : E) ∈ Subtype.val '' K i → z ∈ K i := by
    rintro i z ⟨y, hy, hyz⟩
    rwa [← Subtype.ext hyz]
  refine ⟨fun p => ⟨lin Subtype.val g p, hW p⟩, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [← contMDiffWithinAt_univ, ← ContMDiffWithinAt.subtypeVal_comp_iff]
    exact (lin_smooth 𝓘(ℝ, E) contMDiff_subtype_val hg p).contMDiffWithinAt
  · intro x
    apply Subtype.ext
    simp [lin]
  · intro t _ i x hx
    exact back i _ (hmem i x hx t)
  · apply nbhd
    intro i x hx
    filter_upwards [hgi i x hx] with y hy
    apply back
    simpa [lin] using hy

theorem round (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
    [Fact (Module.finrank ℝ E = n + 1)] (C : ι → Set E)
    (hco : ∀ i, Convex ℝ (C i)) (h0 : ∀ i, (0 : E) ∉ C i)
    (hcone : ∀ i, ∀ c : ℝ, 0 < c → ∀ x ∈ C i, c • x ∈ C i)
    (hlf : LocallyFinite (fun i => {x : Metric.sphere (0 : E) 1 | (x : E) ∈ C i}))
    (hcl : ∀ i, IsClosed {x : Metric.sphere (0 : E) 1 | (x : E) ∈ C i})
    (hun : (⋃ i, {x : Metric.sphere (0 : E) 1 | (x : E) ∈ C i}) = Set.univ) :
    ∃ h : ℝ × Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1,
      OMA.S_mo_234778_c2.IsBlurring (𝓡 n)
        (fun i => {x : Metric.sphere (0 : E) 1 | (x : E) ∈ C i}) h := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ (Fact.out (p := Module.finrank ℝ E = n + 1))
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨g, hg, hgK⟩ := key (𝓡 n) (Subtype.val : Metric.sphere (0 : E) 1 → E) _ hlf hcl
  have hgi : ∀ i, ∀ x : Metric.sphere (0 : E) 1, (x : E) ∈ C i → ∀ᶠ y in 𝓝 x, g y ∈ C i :=
    fun i x hx => hgK i _ (hco i) (fun y hy => hy) x hx
  have hmem : ∀ i, ∀ x : Metric.sphere (0 : E) 1, (x : E) ∈ C i → ∀ t,
      lin Subtype.val g (t, x) ∈ C i :=
    fun i x hx t => lin_mem (hco i) hx (hgi i x hx).self_of_nhds t
  have hne : ∀ p : ℝ × Metric.sphere (0 : E) 1, lin Subtype.val g p ≠ 0 := by
    rintro ⟨t, x⟩ h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hun ▸ Set.mem_univ x)
    exact h0 i (h ▸ hmem i x hi t)
  have hS : ∀ p : ℝ × Metric.sphere (0 : E) 1,
      ‖lin Subtype.val g p‖⁻¹ • lin Subtype.val g p ∈ Metric.sphere (0 : E) 1 := by
    intro p
    simp [norm_smul, hne p]
  have hnorm : ∀ i (v : E), v ∈ C i → ‖v‖⁻¹ • v ∈ C i := fun i v hv =>
    hcone i _ (inv_pos.2 (norm_pos_iff.2 fun h => h0 i (h ▸ hv))) v hv
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × Metric.sphere (0 : E) 1 => ‖lin Subtype.val g p‖⁻¹ • lin Subtype.val g p) := by
    intro p
    have h1 : ContDiffAt ℝ ∞ (fun v : E => ‖v‖⁻¹ • v) (lin Subtype.val g p) :=
      ((contDiffAt_norm ℝ (hne p)).inv (norm_ne_zero_iff.2 (hne p))).smul contDiffAt_id
    exact h1.contMDiffAt.comp p (lin_smooth (𝓡 n) contMDiff_coe_sphere hg p)
  refine ⟨_, hsm.codRestrict_sphere hS, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    have : ‖(x : E)‖ = 1 := by simpa using x.2
    simp [lin, this]
  · intro t _ i x hx
    exact hnorm i _ (hmem i x hx t)
  · apply nbhd
    intro i x hx
    filter_upwards [hgi i x hx] with y hy
    have := hnorm i _ hy
    simpa [lin] using this

end Blur234778

theorem OMA.solution : type_of% @OMA.S_mo_234778_c2.main := by
  refine ⟨?_, ?_⟩
  · intro E ι _ _ _ W K a b c d
    exact Blur234778.flat E ι W K a b c d
  · intro E ι _ _ n _ C a b c d e f
    exact Blur234778.round E ι n C a b c d e f
