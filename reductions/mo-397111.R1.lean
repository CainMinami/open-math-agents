import OMAStatements.S_mo_397111
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

-- Reduction mo-397111.R1 of Stability of Ricci-flat Fujiki class $\mathcal C$ by small deformations
-- Credit: @MonMothma1ABY

/-!
The deformation question separates into four geometric inputs. The proof below
handles the passage from very general to all parameters and the composition of
modifications. It allows the Kähler sources to vary in dimension and with the
parameter. It also allows disconnected fibres.

For the canonical bundle input compare Anthes, Cattaneo, Rollenske and Tomassini,
arXiv:1711.05107, section 3. The fixed manifold input is motivated by Remmert's
proper mapping theorem and Varouchas's characterization of class C. The generic
and specialization inputs are separate questions. In particular, the latter
allows countably many exceptions which may accumulate inside the disc.
-/

namespace OMA.R_mo_397111_R1

open Bundle Manifold Set Filter Topology Metric
open scoped ContDiff Manifold
open OMA.S_mo_397111

universe u v w

/-- Fibrewise holomorphic top forms with a closed total zero set and no central
zeros. Setting the forms to zero outside an open neighbourhood is allowed. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (B : Type) (T : Type) [TopologicalSpace B] [TopologicalSpace T]
    [T2Space B] [T2Space T] [ChartedSpace (Coordinates m) B]
    [ChartedSpace (Coordinates (n + m)) T] [IsManifold (complexModel m) ω B]
    [IsManifold (complexModel (n + m)) ω T] (f : T → B) (b₀ : B)
    (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b))
    (h : HasInducedFibreCharts (m := m) f A),
    IsProperMap f → Function.Surjective f →
    IsSubmersion (complexModel (n + m)) (complexModel m) ω f →
    centralFibreHasTrivialCanonicalBundle f A b₀ h → fibreIsFujiki.{0,0,0} f A b₀ h →
    ∃ η : ∀ b : B, letI := A b; TopForm n (Fibre f b),
      (∀ x, η b₀ x ≠ 0) ∧
      (∀ b : B, letI := A b; letI := (h b).1
        ∀ p : Fibre f b, ContDiffOn ℂ ω (topFormCoefficient (η b) p)
          (chartAt (Coordinates n) p).target) ∧
      IsClosed {t : T | ∃ (b : B) (x : Fibre f b), x.val = t ∧ η b x = 0}

/-- Very general fibres. Away from countably many proper analytic zero sets,
ask for a biholomorphism to the central fibre or just one submersion point
over each component from a compact Kähler source. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (B : Type) (T : Type) [TopologicalSpace B] [TopologicalSpace T]
    [T2Space B] [T2Space T] [ChartedSpace (Coordinates m) B]
    [ChartedSpace (Coordinates (n + m)) T] [IsManifold (complexModel m) ω B]
    [IsManifold (complexModel (n + m)) ω T] (f : T → B) (b₀ : B)
    (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b))
    (h : HasInducedFibreCharts (m := m) f A),
    IsProperMap f → Function.Surjective f →
    IsSubmersion (complexModel (n + m)) (complexModel m) ω f →
    fibreIsFujiki.{0,0,0} f A b₀ h →
    (∀ᶠ b in 𝓝 b₀, centralFibreHasTrivialCanonicalBundle f A b h) →
    let e := chartAt (Coordinates m) b₀
    ∃ (r : ℝ) (F : ℕ → Coordinates m → ℂ), 0 < r ∧
      ball (e b₀) r ⊆ e.target ∧
      (∀ k, AnalyticOnNhd ℂ (F k) (ball (e b₀) r) ∧ ∃ x ∈ ball (e b₀) r, F k x ≠ 0) ∧
      ∀ x ∈ ball (e b₀) r, (∀ k, F k x ≠ 0) →
        let b := e.symm x
        letI := A b₀
        letI := A b
        Nonempty (Fibre f b₀ ≃ₘ^ω⟮complexModel n, complexModel n⟯ Fibre f b) ∨
        ∀ x : Fibre f b,
          ∃ (d : ℕ) (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
            (_ : ChartedSpace (Coordinates d) Y) (_ : IsManifold (realModel d) ∞ Y)
            (_ : IsManifold (complexModel d) ω Y) (g : SmoothMetric (n := d) (Y := Y))
            (p : Y → Fibre f b) (y : Y), IsKahlerMetric g ∧
            ContMDiff (complexModel d) (complexModel n) ω p ∧ p y ∈ connectedComponent x ∧
            IsSubmersionAt (complexModel d) (complexModel n) ω p y

/-- A problem on a single compact manifold. Starting from Kähler images
meeting each component in a set with interior, find a compact class C model
with connected fibres and a dense local isomorphism locus. -/
def H3 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (complexModel n) ω X],
    HasTrivialCanonicalBundle n X →
    (∀ x : X,
      ∃ (d : ℕ) (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (_ : ChartedSpace (Coordinates d) Y) (_ : IsManifold (realModel d) ∞ Y)
        (_ : IsManifold (complexModel d) ω Y) (g : SmoothMetric (n := d) (Y := Y))
        (p : Y → X), IsKahlerMetric g ∧ ContMDiff (complexModel d) (complexModel n) ω p ∧
          (interior (range p ∩ connectedComponent x)).Nonempty) →
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CompactSpace Z)
      (_ : ChartedSpace (Coordinates n) Z) (_ : IsManifold (complexModel n) ω Z)
      (q : Z → X), IsFujiki.{0,0} n Z ∧ Function.Surjective q ∧
      ContMDiff (complexModel n) (complexModel n) ω q ∧
      (∀ x, IsPreconnected (q ⁻¹' {x})) ∧
      Dense {z | IsLocalDiffeomorphAt (complexModel n) (complexModel n) ω q z}

/-- Specialization along an injective holomorphic disc on which all canonical
bundles are trivial. Only the centre needs new submersion points. -/
def H4 : Prop :=
  ∀ (n m : ℕ) (B : Type) (T : Type) [TopologicalSpace B] [TopologicalSpace T]
    [T2Space B] [T2Space T] [ChartedSpace (Coordinates m) B]
    [ChartedSpace (Coordinates (n + m)) T] [IsManifold (complexModel m) ω B]
    [IsManifold (complexModel (n + m)) ω T] (f : T → B) (b₀ : B)
    (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b))
    (h : HasInducedFibreCharts (m := m) f A),
    IsProperMap f → Function.Surjective f →
    IsSubmersion (complexModel (n + m)) (complexModel m) ω f →
    ∀ γ : ℂ → B, γ 0 = b₀ → ContMDiffOn 𝓘(ℂ, ℂ) (complexModel m) ω γ (ball 0 2) →
      InjOn γ (ball 0 2) →
      (∀ t ∈ ball (0 : ℂ) 2, centralFibreHasTrivialCanonicalBundle f A (γ t) h) →
      {t ∈ ball (0 : ℂ) 2 | ¬ fibreIsFujiki.{0,0,0} f A (γ t) h}.Countable →
      letI := A b₀
      ∀ x : Fibre f b₀,
        ∃ (d : ℕ) (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
          (_ : ChartedSpace (Coordinates d) Y) (_ : IsManifold (realModel d) ∞ Y)
          (_ : IsManifold (complexModel d) ω Y) (g : SmoothMetric (n := d) (Y := Y))
          (p : Y → Fibre f b₀) (y : Y), IsKahlerMetric g ∧
          ContMDiff (complexModel d) (complexModel n) ω p ∧ p y ∈ connectedComponent x ∧
          IsSubmersionAt (complexModel d) (complexModel n) ω p y

section Topological

variable {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z] {p : X → Z}

/-- A closed surjection pulls dense sets back to dense sets when the points
in singleton fibres are dense in its domain. -/
lemma dense_pullback (hp : IsClosedMap p) (hs : Function.Surjective p)
    (h : Dense {x | ∀ y, p y = p x → y = x}) {V : Set Z} (hd : Dense V) :
    Dense (p ⁻¹' V) := by
  rw [dense_iff_inter_open] at *
  intro U ho hne
  obtain ⟨x, hx, hsing⟩ := h U ho hne
  have hmem : p x ∈ (p '' Uᶜ)ᶜ := by
    rintro ⟨y, hy, he⟩
    exact hy ((hsing y he).symm ▸ hx)
  obtain ⟨z, hz, hv⟩ := hd _ (hp _ ho.isClosed_compl).isOpen_compl ⟨_, hmem⟩
  obtain ⟨y, rfl⟩ := hs z
  exact ⟨y, Classical.byContradiction fun hy => hz ⟨y, hy, rfl⟩, hv⟩

/-- Saturate the local injectivity condition by excluding the closed image
of the complement of a good neighbourhood. -/
lemma open_good (hp : IsClosedMap p) (hs : Function.Surjective p)
    {R : X → Prop}
    (h : Dense {x | (∀ y, p y = p x → y = x) ∧
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn p U ∧ ∀ y ∈ U, R y})
    (hc : Continuous p) :
    ∃ V : Set Z, IsOpen V ∧ Dense V ∧ Dense (p ⁻¹' V) ∧
      BijOn p (p ⁻¹' V) V ∧ ∀ y, p y ∈ V → R y := by
  let V : Set Z := {z | ∃ U : Set X, IsOpen U ∧ InjOn p U ∧ (∀ y ∈ U, R y) ∧ z ∉ p '' Uᶜ}
  have hpre : ∀ {z}, z ∈ V → ∃ U : Set X, InjOn p U ∧ (∀ y ∈ U, R y) ∧ ∀ y, p y = z → y ∈ U := by
    rintro z ⟨U, -, hi, hr, hz⟩
    exact ⟨U, hi, hr, fun y he => Classical.byContradiction fun hy => hz ⟨y, hy, he⟩⟩
  have hd : Dense (p ⁻¹' V) := by
    apply h.mono
    rintro x ⟨hsing, U, ho, hx, hi, hr⟩
    refine ⟨U, ho, hi, hr, ?_⟩
    rintro ⟨y, hy, he⟩
    exact hy ((hsing y he).symm ▸ hx)
  refine ⟨V, ?_, ?_, hd, ⟨fun _ hmem => hmem, ?_, ?_⟩, ?_⟩
  · apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨U, ho, hi, hr, hz⟩
    exact ⟨(p '' Uᶜ)ᶜ, fun _ hw => ⟨U, ho, hi, hr, hw⟩,
      (hp _ ho.isClosed_compl).isOpen_compl, hz⟩
  · intro z
    obtain ⟨x, rfl⟩ := hs z
    exact (closure_mono (image_preimage_subset p V))
      (image_closure_subset_closure_image hc ⟨x, hd x, rfl⟩)
  · intro x hx y _ he
    obtain ⟨U, hi, -, hu⟩ := hpre hx
    exact hi (hu x rfl) (hu y he.symm) he
  · intro z hz
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨x, hz, rfl⟩
  · intro y hy
    obtain ⟨U, -, hr, hu⟩ := hpre hy
    exact hr y (hu y rfl)

end Topological

section Models

variable {n : ℕ} {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
  [ChartedSpace (Coordinates n) X] [ChartedSpace (Coordinates n) Z]

/-- A point isolated in its connected fibre is the whole fibre. -/
lemma single_of_connected [T2Space X]
    {p : X → Z} (hc : ∀ z, IsPreconnected (p ⁻¹' {z}))
    {x : X} (hl : IsLocalDiffeomorphAt (complexModel n) (complexModel n) ω p x)
    (y : X) (he : p y = p x) : y = x := by
  obtain ⟨e, hx, h⟩ := hl
  by_contra hne
  have hu : p ⁻¹' {p x} ⊆ e.source ∪ ({x} : Set X)ᶜ := by
    intro a _
    by_cases ha : a = x
    · exact Or.inl (ha.symm ▸ hx)
    · exact Or.inr ha
  obtain ⟨z, hz, hzs, hzx⟩ := hc (p x) _ _ e.open_source isOpen_compl_singleton hu
    ⟨x, rfl, hx⟩ ⟨y, he, hne⟩
  exact hzx (e.toPartialEquiv.injOn hzs hx ((h hzs).symm.trans (Eq.trans hz (h hx))))

variable [IsManifold (complexModel n) ω X] [IsManifold (complexModel n) ω Z]

/-- Descent through a proper holomorphic surjection with a dense set of
one-point fibres where the map is locally biholomorphic. No compatibility
with the exceptional set of the first modification is assumed. -/
lemma descend_model [T2Space Z] [CompactSpace X] (p : X → Z)
    (hp : ContMDiff (complexModel n) (complexModel n) ω p)
    (hs : Function.Surjective p)
    (hd : Dense {x | (∀ y, p y = p x → y = x) ∧
      IsLocalDiffeomorphAt (complexModel n) (complexModel n) ω p x})
    (hX : IsFujiki.{u,w} n X) : IsFujiki.{v,w} n Z := by
  have hr : Dense {x | (∀ y, p y = p x → y = x) ∧
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn p U ∧
        ∀ y ∈ U, Function.Bijective (mfderiv (complexModel n) (complexModel n) p y)} := by
    apply hd.mono
    rintro x ⟨hx, e, hex, he⟩
    refine ⟨hx, e.source, e.open_source, hex, ?_, ?_⟩
    · intro a ha b hb hab
      exact e.toPartialEquiv.injOn ha hb ((he ha).symm.trans (hab.trans (he hb)))
    · intro y hy
      have hy' : IsLocalDiffeomorphAt (complexModel n) (complexModel n) ω p y := ⟨e, hy, he⟩
      exact (hy'.mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨V, hVo, _, hVd, hVb, hVr⟩ := open_good hp.continuous.isClosedMap hs hr hp.continuous
  obtain ⟨Y, t, t₂, k, a, r, c, g, q, hg, hq, hqs, hqc, U, hUo, hUd, hUd', hUb, hUr⟩ := hX
  have hdq : Dense {y | ∀ y', q y' = q y → y' = y} := by
    apply hUd'.mono
    intro y hy y' heq
    exact hUb.injOn (show q y' ∈ U from heq.symm ▸ (show q y ∈ U from hy)) hy heq
  have hgood : Dense (U ∩ p ⁻¹' V) := by
    rw [dense_iff_inter_open]
    intro S ho hne
    obtain ⟨x, ⟨hsx, hux⟩, hvx⟩ := dense_iff_inter_open.mp hVd (S ∩ U) (ho.inter hUo)
      (dense_iff_inter_open.mp hUd S ho hne)
    exact ⟨x, hsx, hux, hvx⟩
  -- Discard values also hit by the exceptional set of the first map.
  let D := V ∩ (p '' Uᶜ)ᶜ
  have hD : p ⁻¹' D = U ∩ p ⁻¹' V := by
    ext x
    change (p x ∈ V ∧ p x ∉ p '' Uᶜ) ↔ x ∈ U ∧ p x ∈ V
    constructor
    · exact fun h => ⟨Classical.byContradiction fun hx => h.2 ⟨x, hx, rfl⟩, h.1⟩
    · rintro ⟨hu, hv⟩
      refine ⟨hv, ?_⟩
      rintro ⟨y, hy, he⟩
      have hxy := hVb.injOn (show p y ∈ V by rw [he]; exact hv) hv he
      exact hy (hxy.symm ▸ hu)
  have hDp : Dense (p ⁻¹' D) := hD.symm ▸ hgood
  refine ⟨Y, t, t₂, k, a, r, c, g, p ∘ q, hg, hp.continuous.isProperMap.comp hq,
    hs.comp hqs, hp.comp hqc, D, hVo.inter (hp.continuous.isClosedMap _ hUo.isClosed_compl).isOpen_compl,
    ?_, dense_pullback hq.isClosedMap hqs hdq hDp, ⟨fun _ hy => hy, ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := hs z
    exact (closure_mono (image_preimage_subset p D))
      (image_closure_subset_closure_image hp.continuous ⟨x, hDp x, rfl⟩)
  · intro a' ha b' hb he
    have ha' : q a' ∈ U ∩ p ⁻¹' V := hD ▸ (show q a' ∈ p ⁻¹' D from ha)
    have hb' : q b' ∈ U ∩ p ⁻¹' V := hD ▸ (show q b' ∈ p ⁻¹' D from hb)
    exact hUb.injOn ha'.1 hb'.1 (hVb.injOn ha'.2 hb'.2 he)
  · intro z hz
    obtain ⟨y, rfl⟩ := (hs.comp hqs) z
    exact ⟨y, hz, rfl⟩
  · intro y hy
    have hy' : q y ∈ U ∩ p ⁻¹' V := hD ▸ (show q y ∈ p ⁻¹' D from hy)
    rw [mfderiv_comp y ((hp (q y)).mdifferentiableAt (by simp))
      ((hqc y).mdifferentiableAt (by simp))]
    exact (hVr (q y) hy'.2).comp (hUr y hy'.1)

/-- Transport the central modification unchanged on a biholomorphic fibre. -/
lemma fujiki_transport (e : X ≃ₘ^ω⟮complexModel n, complexModel n⟯ Z)
    (hx : IsFujiki.{u,w} n X) : IsFujiki.{v,w} n Z := by
  obtain ⟨Y, t, t₂, k, a, r, c, g, p, hg, hp, hs, hc, U, ho, hd, hd', hb, hr⟩ := hx
  let E := e.toHomeomorph
  refine ⟨Y, t, t₂, k, a, r, c, g, e ∘ p, hg, E.isProperMap.comp hp,
    E.surjective.comp hs, e.contMDiff.comp hc, E '' U, E.isOpenMap _ ho, ?_, ?_, ?_, ?_⟩
  · rw [dense_iff_closure_eq, ← E.image_closure, hd.closure_eq, image_univ,
      E.surjective.range_eq]
  · change Dense ((E ∘ p) ⁻¹' E '' U)
    simpa [Set.preimage_comp] using hd'
  · have eq : (e ∘ p) ⁻¹' (E '' U) = p ⁻¹' U := by
      change (E ∘ p) ⁻¹' (E '' U) = p ⁻¹' U
      simp [Set.preimage_comp]
    rw [eq]
    exact (E.injective.injOn.bijOn_image).comp hb
  · intro y hy
    have hpy : p y ∈ U := by
      change E (p y) ∈ E '' U at hy
      simpa using hy
    rw [mfderiv_comp y ((e.contMDiff (p y)).mdifferentiableAt (by simp))
      ((hc y).mdifferentiableAt (by simp))]
    exact (e.mfderivToContinuousLinearEquiv (by simp) (p y)).bijective.comp (hr y hpy)

end Models

/-- The projected open chart provides an open subset of the image. -/
lemma open_piece {d n : ℕ} {Y : Type w} {X : Type u}
    [TopologicalSpace Y] [TopologicalSpace X]
    [ChartedSpace (Coordinates d) Y] [ChartedSpace (Coordinates n) X]
    {p : Y → X} {y : Y} (h : IsSubmersionAt (complexModel d) (complexModel n) ω p y) :
    p y ∈ interior (range p) := by
  obtain ⟨F, normF, spaceF, ⟨⟨a, b, hy, hp, _, _, hmap, e, he⟩⟩⟩ := h
  let proj : Coordinates d → Coordinates n := Prod.fst ∘ e
  have hopen : IsOpenMap proj := isOpenMap_fst.comp e.toHomeomorph.isOpenMap
  have heq (z : Y) (hz : z ∈ a.source) : b (p z) = proj (a z) := by
    have hz' : a z ∈ (a.extend (complexModel d)).target :=
      (a.extend (complexModel d)).map_source (by simpa [complexModel] using hz)
    have hze : b (p (a.symm (a z))) = proj (a z) := he hz'
    rwa [a.left_inv hz] at hze
  apply mem_interior_iff_mem_nhds.mpr
  have hv : b (p y) ∈ proj '' a.target := ⟨a y, a.map_source hy, (heq y hy).symm⟩
  apply mem_of_superset ((b.isOpen_inter_preimage (hopen _ a.open_target)).mem_nhds
    (show p y ∈ b.source ∩ b ⁻¹' (proj '' a.target) from ⟨hp, hv⟩))
  rintro x ⟨hx, u, hu, he'⟩
  refine ⟨a.symm u, b.injOn (hmap (a.map_target hu)) hx ?_⟩
  rw [heq _ (a.map_target hu), a.right_inv hu]
  exact he'

lemma resolve_dominant (hs : H3) {n : ℕ} {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace (Coordinates n) X]
    [IsManifold (complexModel n) ω X] (hk : HasTrivialCanonicalBundle n X)
    (h : ∀ x : X,
      ∃ (d : ℕ) (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (_ : ChartedSpace (Coordinates d) Y) (_ : IsManifold (realModel d) ∞ Y)
        (_ : IsManifold (complexModel d) ω Y) (g : SmoothMetric (n := d) (Y := Y))
        (p : Y → X) (y : Y), IsKahlerMetric g ∧
        ContMDiff (complexModel d) (complexModel n) ω p ∧ p y ∈ connectedComponent x ∧
        IsSubmersionAt (complexModel d) (complexModel n) ω p y) :
    IsFujiki.{0,0} n X := by
  let _ := ChartedSpace.locallyConnectedSpace (Coordinates n) X
  have h' : ∀ x : X,
      ∃ (d : ℕ) (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (_ : ChartedSpace (Coordinates d) Y) (_ : IsManifold (realModel d) ∞ Y)
        (_ : IsManifold (complexModel d) ω Y) (g : SmoothMetric (n := d) (Y := Y))
        (p : Y → X), IsKahlerMetric g ∧ ContMDiff (complexModel d) (complexModel n) ω p ∧
          (interior (range p ∩ connectedComponent x)).Nonempty := by
    intro x
    obtain ⟨d, Y, t, t₂, k, a, r, c, g, p, y, hg, hol, hy, hr⟩ := h x
    refine ⟨d, Y, t, t₂, k, a, r, c, g, p, hg, hol, p y, ?_⟩
    rw [interior_inter, isOpen_connectedComponent.interior_eq]
    exact ⟨open_piece hr, hy⟩
  obtain ⟨Z, t, t₂, k, a, c, q, hz, hq, hol, hc, hd⟩ := hs n X hk h'
  apply descend_model q hol hq _ hz
  exact hd.mono fun _ hloc => ⟨single_of_connected hc hloc, hloc⟩

/-- Properness turns nonvanishing on one fibre into simultaneous nonvanishing
over an open neighbourhood. -/
lemma local_volume (h₁ : H1) :
  ∀ (n m : ℕ) (B : Type) (T : Type) [TopologicalSpace B] [TopologicalSpace T]
    [T2Space B] [T2Space T] [ChartedSpace (Coordinates m) B]
    [ChartedSpace (Coordinates (n + m)) T] [IsManifold (complexModel m) ω B]
    [IsManifold (complexModel (n + m)) ω T] (f : T → B) (b₀ : B)
    (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b))
    (h : HasInducedFibreCharts (m := m) f A),
    IsProperMap f → Function.Surjective f →
    IsSubmersion (complexModel (n + m)) (complexModel m) ω f →
    centralFibreHasTrivialCanonicalBundle f A b₀ h → fibreIsFujiki.{0,0,0} f A b₀ h →
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ ∀ b ∈ V, centralFibreHasTrivialCanonicalBundle f A b h := by
  intro n m B T _ _ _ _ _ _ _ _ f b₀ A h hp hs hsub hk hf
  obtain ⟨η, hη, hh, hclosed⟩ := h₁ n m B T f b₀ A h hp hs hsub hk hf
  refine ⟨_, (hp.isClosedMap _ hclosed).isOpen_compl, ?_, ?_⟩
  · rintro ⟨t, ⟨b, x, rfl, hx⟩, he⟩
    have hb : b = b₀ := x.property.symm.trans he
    subst b
    exact hη x hx
  · intro b hb
    exact ⟨η b, fun x hx => hb ⟨x.val, ⟨b, x, rfl, hx⟩, x.property⟩, hh b⟩

lemma countable_zeros {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 2)) (h : g 1 ≠ 0) :
    {t ∈ ball (0 : ℂ) 2 | g t = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_nhdsNE.mpr
  intro z hz
  have hn : ¬ ∃ᶠ t in 𝓝[≠] z, g t = (0 : ℂ) := by
    intro hf
    have he := hg.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_const (v := (0 : ℂ))) (convex_ball (0 : ℂ) (2 : ℝ)).isPreconnected hz.1 hf
    exact h (he (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by simp))
  rw [inf_principal_eq_bot]
  filter_upwards [not_frequently.mp hn] with y hy
  exact fun hzy => hy hzy.2

/-- The identity theorem and Baire category give a point at which none of the
countably many functions vanishes, in any prescribed open patch. -/
lemma common_nonzero {m : ℕ} {D : Set (Coordinates m)} (hD : IsOpen D)
    (hc : IsPreconnected D) {F : ℕ → Coordinates m → ℂ}
    (hF : ∀ k, AnalyticOnNhd ℂ (F k) D ∧ ∃ x ∈ D, F k x ≠ 0)
    {U : Set (Coordinates m)} (hU : IsOpen U) (h : (D ∩ U).Nonempty) :
    ∃ a ∈ U, ∀ k, F k a ≠ 0 := by
  let _ : BaireSpace D := hD.baireSpace
  let G (k : ℕ) : Set D := {x | F k x ≠ 0}
  have ho : ∀ k, IsOpen (G k) := by
    intro k
    have hc' : Continuous (fun x : D => F k x) :=
      continuousOn_iff_continuous_domRestrict.mp (hF k).1.continuousOn
    exact isOpen_ne_fun hc' continuous_const
  have hd : ∀ k, Dense (G k) := by
    intro k
    apply dense_iff_inter_open.mpr
    rintro V hV ⟨y, hy⟩
    by_contra hn
    have he : F k =ᶠ[𝓝 (y : Coordinates m)] fun _ => 0 := by
      filter_upwards [(hD.isOpenMap_subtype_val _ hV).mem_nhds (mem_image_of_mem _ hy)]
        with a ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact Classical.byContradiction fun hz => hn ⟨b, hb, hz⟩
    obtain ⟨ha, x, hx, hne⟩ := hF k
    exact hne (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc y.property he hx)
  obtain ⟨x, hx, hxu⟩ := h
  obtain ⟨a, ha, hau⟩ := (dense_iInter_of_isOpen ho hd).exists_mem_open
    (hU.preimage (continuous_subtype_val (p := fun x => x ∈ D))) ⟨⟨x, hx⟩, hxu⟩
  exact ⟨a, hau, fun k => mem_iInter.mp ha k⟩

/-- Pick a direction after fixing the exceptional point. On the resulting
disc each defining function has nonzero value at parameter one, so its zeros
are isolated. The union of all the zero sets need only be countable. -/
lemma avoiding_line {m : ℕ} {D U : Set (Coordinates m)} (hD : IsOpen D)
    (hc : IsPreconnected D) {F : ℕ → Coordinates m → ℂ}
    (hF : ∀ k, AnalyticOnNhd ℂ (F k) D ∧ ∃ x ∈ D, F k x ≠ 0)
    (hU : IsOpen U) {x : Coordinates m} (hx : x ∈ D ∩ U) (hz : ∃ k, F k x = 0) :
    ∃ v : Coordinates m, v ≠ 0 ∧
      (∀ t ∈ ball (0 : ℂ) 2, x + t • v ∈ D ∩ U) ∧
      {t ∈ ball (0 : ℂ) 2 | ∃ k, F k (x + t • v) = 0}.Countable := by
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp (hD.inter hU) x hx
  obtain ⟨a, ha, ha'⟩ := common_nonzero hD hc hF (isOpen_ball (x := x) (ε := r / 2))
    ⟨x, hx.1, mem_ball_self (half_pos hr)⟩
  have hv : a - x ≠ 0 := by
    obtain ⟨k, hk⟩ := hz
    exact sub_ne_zero.mpr fun he => ha' k (he.symm ▸ hk)
  have hl : ∀ t ∈ ball (0 : ℂ) 2, x + t • (a - x) ∈ D ∩ U := by
    intro t ht
    apply hr'
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [mem_ball, dist_zero_right] at ht
    rw [mem_ball, dist_eq_norm] at ha
    calc
      _ ≤ 2 * ‖a - x‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
      _ < r := by linarith
  refine ⟨a - x, hv, hl, ?_⟩
  have hk : ∀ k, {t ∈ ball (0 : ℂ) 2 | F k (x + t • (a - x)) = 0}.Countable := by
    intro k
    apply countable_zeros (g := fun t => F k (x + t • (a - x)))
    · intro t ht
      have haff : AnalyticAt ℂ (fun z : ℂ => x + z • (a - x)) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact ((hF k).1 _ (hl t ht).1).comp (f := fun z : ℂ => x + z • (a - x)) haff
    · simpa using ha' k
  apply (countable_iUnion hk).mono
  rintro t ⟨ht, k, he⟩
  exact mem_iUnion.mpr ⟨k, ht, he⟩

lemma line_in_chart {m : ℕ} {B : Type v} [TopologicalSpace B]
    [ChartedSpace (Coordinates m) B] [IsManifold (complexModel m) ω B] (b : B)
    {x v : Coordinates m} (hv : v ≠ 0)
    (hl : ∀ t ∈ ball (0 : ℂ) 2, x + t • v ∈ (chartAt (Coordinates m) b).target) :
    let γ := fun t : ℂ => (chartAt (Coordinates m) b).symm (x + t • v)
    ContMDiffOn 𝓘(ℂ, ℂ) (complexModel m) ω γ (ball 0 2) ∧ InjOn γ (ball 0 2) := by
  have ha : AnalyticOnNhd ℂ (fun t : ℂ => x + t • v) (ball 0 2) :=
    fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hd : ContMDiffOn 𝓘(ℂ, ℂ) (complexModel m) ω (fun t : ℂ => x + t • v) (ball 0 2) :=
    contMDiffOn_iff_contDiffOn.mpr (ha.contDiffOn isOpen_ball.uniqueDiffOn)
  refine ⟨contMDiffOn_chart_symm.comp hd hl, ?_⟩
  intro a ha' c hc h
  have he := (chartAt (Coordinates m) b).symm.injOn (hl a ha') (hl c hc) h
  have hz : (a - c) • v = 0 := by rw [sub_smul, add_left_cancel he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)

/-- Resolve the generic points in a chart ball, then slice through each
remaining point inside the neighbourhood of persistence of the volume form. -/
lemma small_result : H1 → H2 → H3 → H4 →
  ∀ (n m : ℕ) (B : Type) (T : Type) [TopologicalSpace B] [TopologicalSpace T]
    [T2Space B] [T2Space T] [ChartedSpace (Coordinates m) B]
    [ChartedSpace (Coordinates (n + m)) T] [IsManifold (complexModel m) ω B]
    [IsManifold (complexModel (n + m)) ω T] (f : T → B) (b₀ : B)
    (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b))
    (h : HasInducedFibreCharts (m := m) f A),
    IsProperMap f → Function.Surjective f →
    IsSubmersion (complexModel (n + m)) (complexModel m) ω f →
    centralFibreHasTrivialCanonicalBundle f A b₀ h → fibreIsFujiki.{0,0,0} f A b₀ h →
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∀ b ∈ U, fibreIsFujiki.{0,0,0} f A b h := by
  intro h₁ h₂ h₃ h₄ n m B T _ _ _ _ _ _ _ _ f b₀ A h hp hs hsub hk hf
  obtain ⟨V, hVo, hV₀, hK⟩ := local_volume h₁ n m B T f b₀ A h hp hs hsub hk hf
  have hnear : ∀ᶠ b in 𝓝 b₀, centralFibreHasTrivialCanonicalBundle f A b h :=
    Filter.eventually_of_mem (hVo.mem_nhds hV₀) hK
  obtain ⟨r, F, hr, ht, hF, hgen⟩ := h₂ n m B T f b₀ A h hp hs hsub hf hnear
  let e := chartAt (Coordinates m) b₀
  let D := ball (e b₀) r
  let W := e.target ∩ e.symm ⁻¹' V
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hVo
  have hcompact (b : B) : CompactSpace (Fibre f b) :=
    isCompact_iff_compactSpace.mp (hp.isCompact_preimage (isCompact_singleton (x := b)))
  have hgood : ∀ x ∈ D ∩ W, (∀ k, F k x ≠ 0) → fibreIsFujiki.{0,0,0} f A (e.symm x) h := by
    intro x hx hn
    let _ := A b₀
    let _ := (h b₀).1
    let _ := A (e.symm x)
    let _ := (h (e.symm x)).1
    let _ := hcompact (e.symm x)
    rcases hgen x hx.1 hn with i | hi
    · exact fujiki_transport i.some hf
    · exact resolve_dominant h₃ (n := n) (X := Fibre f (e.symm x)) (hK _ hx.2.2) hi
  refine ⟨(e.source ∩ e ⁻¹' D) ∩ V, (e.isOpen_inter_preimage isOpen_ball).inter hVo,
    ⟨⟨mem_chart_source _ _, mem_ball_self hr⟩, hV₀⟩, ?_⟩
  rintro b ⟨⟨hb, hd⟩, hv⟩
  have hxb : e.symm (e b) = b := e.left_inv hb
  have hx : e b ∈ D ∩ W := ⟨hd, ht hd, show e.symm (e b) ∈ V by rwa [hxb]⟩
  by_cases hz : ∃ k, F k (e b) = 0
  · obtain ⟨v, hv', hl, hcnt⟩ :=
      avoiding_line isOpen_ball (convex_ball _ _).isPreconnected hF hW hx hz
    let γ : ℂ → B := fun t => e.symm (e b + t • v)
    have hg : γ 0 = b := by simpa [γ] using hxb
    obtain ⟨han, hinj⟩ := line_in_chart b₀ (x := e b) hv' (fun t hₜ => (hl t hₜ).2.1)
    have hgK : ∀ t ∈ ball (0 : ℂ) 2, centralFibreHasTrivialCanonicalBundle f A (γ t) h :=
      fun t hₜ => hK _ (hl t hₜ).2.2
    have hex : {t ∈ ball (0 : ℂ) 2 | ¬ fibreIsFujiki.{0,0,0} f A (γ t) h}.Countable := by
      apply hcnt.mono
      rintro t ⟨ht', hn⟩
      refine ⟨ht', ?_⟩
      by_contra hnone
      exact hn (hgood _ (hl t ht') fun k hk' => hnone ⟨k, hk'⟩)
    let _ := A b
    let _ := (h b).1
    let _ := hcompact b
    exact resolve_dominant h₃ (n := n) (X := Fibre f b) (hK b hv)
      (h₄ n m B T f b A h hp hs hsub γ hg han hinj hgK hex)
  · rw [← hxb]
    exact hgood _ hx fun k he => hz ⟨k, he⟩

/-!
Passing from small presentations to arbitrary universes

The four geometric inputs concern manifolds in Type 0. A compact manifold
has an encoding in a finite union of charts. For a proper map the same
argument works locally on the base. The next lemmas justify using these
encodings even for the chart-dependent definitions of metrics and volume
forms. The base, total space and Kähler model may live in different universes.
-/

open Topology

section Recode
variable {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
  {𝕜 : Type} [NontriviallyNormedField 𝕜] {E : Type} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {s : ℕ∞ω}

lemma by_equiv_manifold [ChartedSpace E X] [IsManifold 𝓘(𝕜,E) s X] (e : Z ≃ₜ X) :
    let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
    let _ := ChartedSpace.comp E X Z
    IsManifold 𝓘(𝕜,E) s Z := by
  let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ := ChartedSpace.comp E X Z
  apply isManifold_of_contDiffOn
  rintro f g ⟨p,hp,a,ha,rfl⟩ ⟨q,hq,b,hb,rfl⟩
  have h : ContDiffOn 𝕜 s (𝓘(𝕜,E) ∘ (a.symm ≫ₕ b) ∘ (𝓘(𝕜,E)).symm)
      ((𝓘(𝕜,E)).symm ⁻¹' (a.symm ≫ₕ b).source ∩ range 𝓘(𝕜,E)) :=
    (HasGroupoid.compatible (G := contDiffGroupoid s 𝓘(𝕜,E)) ha hb).1
  change p ∈ ({e.toOpenPartialHomeomorph} : Set _) at hp
  change q ∈ ({e.toOpenPartialHomeomorph} : Set _) at hq
  obtain rfl := Set.mem_singleton_iff.mp hp
  obtain rfl := Set.mem_singleton_iff.mp hq
  simpa [mfld_simps, Set.preimage, Function.comp_def] using h

lemma by_equiv_smooth [ChartedSpace E X] (e : Z ≃ₜ X) :
    let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
    let _ := ChartedSpace.comp E X Z
    ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,E) s e ∧ ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,E) s e.symm := by
  let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ := ChartedSpace.comp E X Z
  constructor
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    apply contDiffWithinAt_id.congr_of_eventuallyEq
    · refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
      filter_upwards [(chartAt E (e x)).open_target.mem_nhds
        ((chartAt E (e x)).map_source (mem_chart_source _ _))] with z hz
      simpa [mfld_simps, chartAt_comp] using (chartAt E (e x)).right_inv hz
    · simp [mfld_simps, chartAt_comp]
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    apply contDiffWithinAt_id.congr_of_eventuallyEq
    · refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
      filter_upwards [(chartAt E x).open_target.mem_nhds
        ((chartAt E x).map_source (mem_chart_source _ _))] with z hz
      simpa [mfld_simps, chartAt_comp] using (chartAt E x).right_inv hz
    · simp [mfld_simps, chartAt_comp]

/-- With the transported atlas, tangent vectors in the chosen charts already
have identical coordinates. This also identifies the inverse chart derivatives. -/
lemma derivative_in_relabelled_chart [ChartedSpace E X]
    [IsManifold 𝓘(𝕜,E) 1 X] (e : Z ≃ₜ X) (p : Z) (z : E) :
    let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
    let _ := ChartedSpace.comp E X Z
    z ∈ (chartAt E p).target →
    ∀ a : E, (mfderiv 𝓘(𝕜,E) 𝓘(𝕜,E) (chartAt E p).symm z a : E) =
      (mfderiv 𝓘(𝕜,E) 𝓘(𝕜,E) (chartAt E (e p)).symm z a : E) := by
  let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ := ChartedSpace.comp E X Z
  let _ := by_equiv_manifold (𝕜 := 𝕜) (E := E) (s := 1) e
  dsimp only
  intro hz a
  have h1 : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,E) (chartAt E p).symm z :=
    ((contMDiffOn_chart_symm (n := 1)).contMDiffAt ((chartAt E p).open_target.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hz' : z ∈ (chartAt E (e p)).target := hz.1
  have h2 : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,E) (chartAt E (e p)).symm z :=
    ((contMDiffOn_chart_symm (n := 1)).contMDiffAt
      ((chartAt E (e p)).open_target.mem_nhds hz')).mdifferentiableAt (by simp)
  unfold mfderiv
  erw [if_pos h1, if_pos h2]
  simp [writtenInExtChartAt, mfld_simps, chartAt_comp, Function.comp_def, TangentSpace]
  rfl

end Recode
section
variable {n : ℕ} {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
  [ChartedSpace (Coordinates n) X] [IsManifold (realModel n) ∞ X]

/-- Keep the same inner products in the model vector space. Smoothness follows
by identifying the two tangent bundle coordinate changes on the chart overlap. -/
lemma by_equiv_metric (e : Z ≃ₜ X) (g : SmoothMetric (n := n) (Y := X)) :
    let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
    let _ := ChartedSpace.comp (Coordinates n) X Z
    let _ := by_equiv_manifold (𝕜 := ℝ) (E := Coordinates n) (s := ∞) e
    ∃ g' : SmoothMetric (n := n) (Y := Z), ∀ z a b, g'.inner z a b = g.inner (e z) a b := by
  let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ := ChartedSpace.comp (Coordinates n) X Z
  let _ := by_equiv_manifold (𝕜 := ℝ) (E := Coordinates n) (s := ∞) e
  let G : ∀ z : Z, TangentSpace (realModel n) z →L[ℝ] TangentSpace (realModel n) z →L[ℝ] ℝ :=
    fun z => g.inner (e z)
  refine ⟨⟨G, fun z => g.symm (e z), fun z => g.pos (e z),
    fun z => g.isVonNBounded (e z), ?_⟩, fun _ _ _ => rfl⟩
  intro z
  have hg := g.contMDiff (e z)
  rw [contMDiffAt_section] at hg ⊢
  have he := (by_equiv_smooth (𝕜 := ℝ) (E := Coordinates n) (s := ∞) e).1 z
  apply (hg.comp z he).congr_of_eventuallyEq
  filter_upwards [(chartAt (Coordinates n) z).open_source.mem_nhds (mem_chart_source _ _)] with x hx
  simp only [Function.comp_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  have hx' : e x ∈ (chartAt (Coordinates n) (e z)).source := hx.2
  have hz : x ∈ (trivializationAt (Coordinates n)
      (TangentSpace (realModel n) (M := Z)) z).baseSet := hx
  have hw : e x ∈ (trivializationAt (Coordinates n)
      (TangentSpace (realModel n) (M := X)) (e z)).baseSet := hx'
  have hdz : x ∈ (trivializationAt (Coordinates n →L[ℝ] ℝ)
      (fun t : Z => TangentSpace (realModel n) t →L[ℝ] ℝ) z).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hz, Set.mem_univ _⟩
  have hdw : e x ∈ (trivializationAt (Coordinates n →L[ℝ] ℝ)
      (fun t : X => TangentSpace (realModel n) t →L[ℝ] ℝ) (e z)).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hw, Set.mem_univ _⟩
  ext a b
  simp only [ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hdz,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hdw]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  erw [(tangentBundleCore (realModel n) Z).trivializationAt_symmL (b₀ := z) (b := x) hz,
    (tangentBundleCore (realModel n) X).trivializationAt_symmL (b₀ := e z) (b := e x) hw]
  simp [tangentBundleCore, mfld_simps, chartAt_comp, Function.comp_def, G, TangentSpace]
  rfl

/-- Use equality of the expressions on the open chart target before taking
derivatives of the associated two-form. -/
lemma by_equiv_kahler (e : Z ≃ₜ X) (g : SmoothMetric (n := n) (Y := X)) (hg : IsKahlerMetric g) :
    let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
    let _ := ChartedSpace.comp (Coordinates n) X Z
    let _ := by_equiv_manifold (𝕜 := ℝ) (E := Coordinates n) (s := ∞) e
    ∃ g' : SmoothMetric (n := n) (Y := Z), IsKahlerMetric g' := by
  let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ := ChartedSpace.comp (Coordinates n) X Z
  let _ := by_equiv_manifold (𝕜 := ℝ) (E := Coordinates n) (s := ∞) e
  obtain ⟨g', he⟩ := by_equiv_metric e g
  refine ⟨g', ?_⟩
  intro p z hz a b c
  have eq (t : Coordinates n) (ht : t ∈ (chartAt (Coordinates n) p).target)
      (a b : Coordinates n) : metricInChart g' p t a b = metricInChart g (e p) t a b := by
    have H := derivative_in_relabelled_chart (𝕜 := ℝ) (E := Coordinates n) e p t ht
    unfold metricInChart
    dsimp only
    rw [he]
    let G : X → Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ := fun x => g.inner x
    let D := mfderiv (realModel n) (realModel n) (chartAt (Coordinates n) p).symm t
    have eqv (s : X) : G (e (e.symm s)) = G s := congrArg G (e.apply_symm_apply s)
    change G (e (e.symm ((chartAt (Coordinates n) (e p)).symm t))) (D a) (D b) = _
    rw [eqv]
    exact congrArg₂ (fun u v : Coordinates n =>
      G ((chartAt (Coordinates n) (e p)).symm t) u v) (H a) (H b)
  have eqd (u v : Coordinates n) :
      fderiv ℝ (fun t => kahlerForm g' p t u v) z =
      fderiv ℝ (fun t => kahlerForm g (e p) t u v) z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(chartAt (Coordinates n) p).open_target.mem_nhds hz] with t ht
    exact eq t ht _ _
  rw [eq z hz, eq z hz, eqd, eqd, eqd]
  exact hg (e p) z hz.1 a b c

end
section
variable {n : ℕ} {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
  [ChartedSpace (Coordinates n) X] [IsManifold (complexModel n) ω X]

lemma by_equiv_volume (e : Z ≃ₜ X) (h : HasTrivialCanonicalBundle n X) :
    let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
    let _ := ChartedSpace.comp (Coordinates n) X Z
    let _ := by_equiv_manifold (𝕜 := ℂ) (E := Coordinates n) (s := ω) e
    HasTrivialCanonicalBundle n Z := by
  let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ := ChartedSpace.comp (Coordinates n) X Z
  let _ := by_equiv_manifold (𝕜 := ℂ) (E := Coordinates n) (s := ω) e
  obtain ⟨η, hn, hc⟩ := h
  let η' : TopForm n Z := fun z => η (e z)
  refine ⟨η', fun z => hn (e z), ?_⟩
  intro p
  apply (hc (e p)).congr_mono
  · intro t ht
    have H := derivative_in_relabelled_chart (𝕜 := ℂ) (E := Coordinates n) e p t ht
    let L : X → ContinuousAlternatingMap ℂ (Coordinates n) ℂ (Fin n) := fun x => η x
    let D := mfderiv (complexModel n) (complexModel n) (chartAt (Coordinates n) p).symm t
    let a := (chartAt (Coordinates n) (e p)).symm t
    change L (e (e.symm a)) (fun j => D (EuclideanSpace.single j 1)) = _
    rw [e.apply_symm_apply]
    exact congrArg (fun v : Fin n → Coordinates n => L a v)
      (funext fun j => H (EuclideanSpace.single j 1))
  · exact fun t ht => ht.1

end
/-- Choose a chart index and a coordinate vector for each point in a
finite chart cover of the compact set. -/
lemma small_compact_charts {M : Type u} [TopologicalSpace M] (H : Type)
    [TopologicalSpace H] [ChartedSpace H M] {K : Set M} (hk : IsCompact K) :
    ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ Small.{0} U := by
  let V : M → Set M := fun x => (chartAt H x).source
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover V (fun x => (chartAt H x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source H x⟩)
  let U := ⋃ x ∈ s, V x
  refine ⟨U, isOpen_biUnion fun x _ => (chartAt H x).open_source, hs, ?_⟩
  have pick (x : U) : ∃ i : s, x.val ∈ V i := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp x.property
    obtain ⟨b, hb⟩ := mem_iUnion.mp ha
    exact ⟨⟨a, b⟩, hb⟩
  let p : U → s := fun x => (pick x).choose
  have hpx : ∀ x : U, x.val ∈ V (p x) := by
    intro x
    exact (pick x).choose_spec
  let enc : U → Fin s.card × H := fun x =>
    (Fintype.equivFinOfCardEq (Fintype.card_coe s) (p x), chartAt H (p x : M) x)
  apply small_of_injective (f := enc)
  intro x y h
  have ha : p x = p y :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe s)).injective (congrArg Prod.fst h)
  have he : chartAt H (p x : M) x = chartAt H (p y : M) y := congrArg Prod.snd h
  rw [ha] at he
  exact Subtype.ext ((chartAt H (p y : M)).injOn (ha ▸ hpx x) (hpx y) he)

/-- The complement of the image of the uncovered set is open. Intersect it
with one base chart to get small presentations on both sides of the map. -/
lemma small_open {T : Type u} {B : Type v} [TopologicalSpace T] [TopologicalSpace B]
    {n m : ℕ} [ChartedSpace (Coordinates (n+m)) T] [ChartedSpace (Coordinates m) B]
    {f : T → B} (hp : IsProperMap f) (b : B) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ Small.{0} V ∧ Small.{0} (f ⁻¹' V) := by
  obtain ⟨U, hU, hsub, hu⟩ := small_compact_charts (Coordinates (n+m))
    (hp.isCompact_preimage (isCompact_singleton (x := b)))
  let e := chartAt (Coordinates m) b
  let V := e.source ∩ (f '' Uᶜ)ᶜ
  refine ⟨V, e.open_source.inter (hp.isClosedMap _ hU.isClosed_compl).isOpen_compl,
    ⟨mem_chart_source _ _, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx (hsub he)
  · exact small_of_injective (f := fun x : V => e x)
      fun x y h => Subtype.ext (e.injOn x.property.1 y.property.1 h)
  · have hsub' : f ⁻¹' V ⊆ U := fun x hx => Classical.byContradiction fun hn =>
      hx.2 ⟨x, hn, rfl⟩
    exact small_of_injective (Set.inclusion_injective hsub')

/-- Change the universe of the compact Kähler model, keeping the target fixed. -/
lemma resize_fujiki {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (complexModel n) ω X]
    (h : IsFujiki.{u,w} n X) : IsFujiki.{u,v} n X := by
  obtain ⟨Y, t, t₂, k, a, r, c, g, p, hg, hp, hs, hc, U, ho, hd, hd', hb, hr⟩ := h
  obtain ⟨V, _, hv, hsm⟩ := small_compact_charts (Coordinates n) (isCompact_univ (X := Y))
  have hsm0 : Small.{0} Y := small_of_injective
    (f := fun y : Y => (⟨y, hv (mem_univ y)⟩ : V)) fun _ _ he => congrArg Subtype.val he
  let _ : Small.{v} Y := small_lift Y
  let Z := Shrink.{v} Y
  let tz := (equivShrink.{v} Y).symm.topologicalSpace
  let e : Z ≃ₜ Y := (equivShrink.{v} Y).symm.homeomorph
  let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let az := ChartedSpace.comp (Coordinates n) Y Z
  let rz := by_equiv_manifold (𝕜 := ℝ) (E := Coordinates n) (s := ∞) e
  let cz := by_equiv_manifold (𝕜 := ℂ) (E := Coordinates n) (s := ω) e
  obtain ⟨g', hg'⟩ := by_equiv_kahler e g hg
  obtain ⟨he, he'⟩ := by_equiv_smooth (𝕜 := ℂ) (E := Coordinates n) (s := ω) e
  let i : Z ≃ₘ^ω⟮complexModel n, complexModel n⟯ Y := ⟨e.toEquiv, he, he'⟩
  refine ⟨Z, tz, e.symm.t2Space, e.symm.compactSpace, az, rz, cz, g', p ∘ e, hg',
    hp.comp e.isProperMap, hs.comp e.surjective, hc.comp he, U, ho, hd, ?_, ?_, ?_⟩
  · change Dense (e ⁻¹' (p ⁻¹' U))
    rw [dense_iff_closure_eq, ← e.preimage_closure, hd'.closure_eq, preimage_univ]
  · refine ⟨fun _ hx => hx, ?_, ?_⟩
    · exact fun _ hx _ hy hxy => e.injective (hb.injOn hx hy hxy)
    · intro u hu
      obtain ⟨z, rfl⟩ := (hs.comp e.surjective) u
      exact ⟨z, hu, rfl⟩
  · intro z hz
    rw [mfderiv_comp z ((hc (e z)).mdifferentiableAt (by simp))
      ((he z).mdifferentiableAt (by simp))]
    exact (hr (e z) hz).comp (i.mfderivToContinuousLinearEquiv (by simp) z).bijective

section PullbackCharts

variable {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    {n : ℕ} (e : OpenPartialHomeomorph Z X)

lemma transition_on_patch (a b : OpenPartialHomeomorph X (Coordinates n))
    (h : a.symm ≫ₕ b ∈ contDiffGroupoid ω (complexModel n)) :
    ContDiffOn ℂ ω ((e ≫ₕ a).symm ≫ₕ (e ≫ₕ b)) ((e ≫ₕ a).symm ≫ₕ (e ≫ₕ b)).source := by
  have hh : ContDiffOn ℂ ω (a.symm ≫ₕ b) (a.symm ≫ₕ b).source := by
    simpa [contDiffPregroupoid, complexModel, mfld_simps] using h.1
  apply hh.congr_mono
  · intro z hz
    change b (e (e.symm (a.symm z))) = b (a.symm z)
    exact congrArg b (e.right_inv hz.1.2)
  · intro z hz
    refine ⟨hz.1.1, ?_⟩
    have hb : e (e.symm (a.symm z)) ∈ b.source := hz.2.2
    rwa [e.right_inv (show a.symm z ∈ e.target from hz.1.2)] at hb

lemma patch_compatible (a b : OpenPartialHomeomorph X (Coordinates n))
    (h : a.symm ≫ₕ b ∈ contDiffGroupoid ω (complexModel n)) :
    (e ≫ₕ a).symm ≫ₕ (e ≫ₕ b) ∈ contDiffGroupoid ω (complexModel n) := by
  constructor
  · simpa [contDiffPregroupoid, complexModel, mfld_simps] using transition_on_patch e a b h
  · have hi : b.symm ≫ₕ a ∈ contDiffGroupoid ω (complexModel n) :=
      (contDiffGroupoid ω (complexModel n)).symm h
    simpa [contDiffPregroupoid, complexModel, mfld_simps] using transition_on_patch e b a hi

variable [ChartedSpace (Coordinates n) X]

lemma patch_manifold [IsManifold (complexModel n) ω X] (h : e.source = univ) :
    let _ := e.singletonChartedSpace h
    let _ := ChartedSpace.comp (Coordinates n) X Z
    IsManifold (complexModel n) ω Z := by
  let _ := e.singletonChartedSpace h
  let _ := ChartedSpace.comp (Coordinates n) X Z
  dsimp only
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,hp,a,ha,rfl⟩ ⟨q,hq,b,hb,rfl⟩
  change p ∈ ({e} : Set _) at hp
  change q ∈ ({e} : Set _) at hq
  obtain rfl := Set.mem_singleton_iff.mp hp
  obtain rfl := Set.mem_singleton_iff.mp hq
  exact (patch_compatible _ _ _ (HasGroupoid.compatible ha hb)).1

lemma patch_maximal (h : e.source = univ) (a : OpenPartialHomeomorph X (Coordinates n))
    (ha : a ∈ IsManifold.maximalAtlas (complexModel n) ω X) :
    let _ := e.singletonChartedSpace h
    let _ := ChartedSpace.comp (Coordinates n) X Z
    e ≫ₕ a ∈ IsManifold.maximalAtlas (complexModel n) ω Z := by
  let _ := e.singletonChartedSpace h
  let _ := ChartedSpace.comp (Coordinates n) X Z
  dsimp only
  apply IsManifold.mem_maximalAtlas_iff.mpr
  rintro _ ⟨q,hq,b,hb,rfl⟩
  change q ∈ ({e} : Set _) at hq
  obtain rfl := Set.mem_singleton_iff.mp hq
  obtain ⟨h₁, h₂⟩ := IsManifold.mem_maximalAtlas_iff.mp ha _ hb
  exact ⟨patch_compatible _ _ _ h₁, patch_compatible _ _ _ h₂⟩

end PullbackCharts

/-- Pull back both submersion charts and retain the original projection. -/
lemma patch_submersion {T : Type u} {B : Type v} {S D : Type}
    [TopologicalSpace T] [TopologicalSpace B] [TopologicalSpace S] [TopologicalSpace D]
    {k l : ℕ} [ChartedSpace (Coordinates k) T] [ChartedSpace (Coordinates l) B]
    (i : OpenPartialHomeomorph S T) (j : OpenPartialHomeomorph D B)
    (hi : i.source = univ) (hj : j.source = univ) {f : T → B} {g : S → D}
    (hc : ∀ z, j (g z) = f (i z))
    (hf : IsSubmersion (complexModel k) (complexModel l) ω f) :
    let _ := i.singletonChartedSpace hi
    let _ := j.singletonChartedSpace hj
    let _ := ChartedSpace.comp (Coordinates k) T S
    let _ := ChartedSpace.comp (Coordinates l) B D
    IsSubmersion (complexModel k) (complexModel l) ω g := by
  let _ := i.singletonChartedSpace hi
  let _ := j.singletonChartedSpace hj
  let _ := ChartedSpace.comp (Coordinates k) T S
  let _ := ChartedSpace.comp (Coordinates l) B D
  obtain ⟨F, normF, modF, hF⟩ := hf
  refine ⟨F, normF, modF, ?_⟩
  intro z
  obtain ⟨⟨a, b, ha, hb, hma, hmb, hs, L, hL⟩⟩ := hF (i z)
  refine IsSubmersionAtOfComplement.mk_of_charts L (i ≫ₕ a) (j ≫ₕ b)
    ⟨show z ∈ i.source by simp [hi], ha⟩ ⟨show g z ∈ j.source by simp [hj], ?_⟩
    (patch_maximal i hi a hma) (patch_maximal j hj b hmb) ?_ ?_
  · change j (g z) ∈ b.source
    rwa [hc]
  · intro x hx
    refine ⟨show g x ∈ j.source by simp [hj], ?_⟩
    change j (g x) ∈ b.source
    rw [hc]
    exact hs hx.2
  · intro x hx
    have hx' : x ∈ (i ≫ₕ a).target := by simpa [complexModel, mfld_simps] using hx
    have hax : x ∈ (a.extend (complexModel k)).target := by
      simpa [complexModel, mfld_simps] using (show x ∈ a.target from hx'.1)
    refine Eq.trans ?_ (hL hax)
    change b (j (g (i.symm (a.symm x)))) = b (f (a.symm x))
    rw [hc, i.right_inv (show a.symm x ∈ i.target from hx'.2)]

/-- The same change of charts retains the inclusion for a fibre immersion. -/
lemma patch_immersion {T : Type u} {B : Type v} {S D : Type}
    [TopologicalSpace T] [TopologicalSpace B] [TopologicalSpace S] [TopologicalSpace D]
    {k l : ℕ} [ChartedSpace (Coordinates k) T] [ChartedSpace (Coordinates l) B]
    (i : OpenPartialHomeomorph S T) (j : OpenPartialHomeomorph D B)
    (hi : i.source = univ) (hj : j.source = univ) {f : T → B} {g : S → D}
    (hc : ∀ z, j (g z) = f (i z))
    (hf : IsImmersion (complexModel k) (complexModel l) ω f) :
    let _ := i.singletonChartedSpace hi
    let _ := j.singletonChartedSpace hj
    let _ := ChartedSpace.comp (Coordinates k) T S
    let _ := ChartedSpace.comp (Coordinates l) B D
    IsImmersion (complexModel k) (complexModel l) ω g := by
  let _ := i.singletonChartedSpace hi
  let _ := j.singletonChartedSpace hj
  let _ := ChartedSpace.comp (Coordinates k) T S
  let _ := ChartedSpace.comp (Coordinates l) B D
  obtain ⟨F, normF, modF, hF⟩ := hf
  refine ⟨F, normF, modF, ?_⟩
  intro z
  obtain ⟨⟨a, b, ha, hb, hma, hmb, hs, L, hL⟩⟩ := hF (i z)
  refine IsImmersionAtOfComplement.mk_of_charts L (i ≫ₕ a) (j ≫ₕ b)
    ⟨show z ∈ i.source by simp [hi], ha⟩ ⟨show g z ∈ j.source by simp [hj], ?_⟩
    (patch_maximal i hi a hma) (patch_maximal j hj b hmb) ?_ ?_
  · change j (g z) ∈ b.source
    rwa [hc]
  · intro x hx
    refine ⟨show g x ∈ j.source by simp [hj], ?_⟩
    change j (g x) ∈ b.source
    rw [hc]
    exact hs hx.2
  · intro x hx
    have hx' : x ∈ (i ≫ₕ a).target := by simpa [complexModel, mfld_simps] using hx
    have hax : x ∈ (a.extend (complexModel k)).target := by
      simpa [complexModel, mfld_simps] using (show x ∈ a.target from hx'.1)
    refine Eq.trans ?_ (hL hax)
    change b (j (g (i.symm (a.symm x)))) = b (f (a.symm x))
    rw [hc, i.right_inv (show a.symm x ∈ i.target from hx'.2)]

lemma present_open {X : Type u} [TopologicalSpace X] [T2Space X] {U : Set X}
    (hu : IsOpen U) (hne : U.Nonempty) (hs : Small.{0} U) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (i : OpenPartialHomeomorph S X),
      i.source = univ ∧ i.target = U ∧ IsOpenEmbedding i := by
  let S := Shrink.{0} U
  let t := (equivShrink.{0} U).symm.topologicalSpace
  let e : S ≃ₜ U := (equivShrink.{0} U).symm.homeomorph
  let _ : Nonempty S := hne.to_subtype.map e.symm
  let f : S → X := fun s => (e s).val
  have h : IsOpenEmbedding f := hu.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  refine ⟨S, t, e.symm.t2Space, h.toOpenPartialHomeomorph f, rfl, ?_, h⟩
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (e z).property
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

section Rectangle

variable {B : Type v} {T : Type u} {S D : Type} [TopologicalSpace B] [TopologicalSpace T]
    [TopologicalSpace S] [TopologicalSpace D] {i : S → T} {j : D → B}
    {f : T → B} {g : S → D}

/-- The square is a restriction over an open set. Compact preimages can be
checked after applying the embeddings of both spaces. -/
lemma proper_rectangle [T2Space D] [CompactlyCoherentSpace D]
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) (hp : IsProperMap f)
    (hc : ∀ z, j (g z) = f (i z)) (hr : ∀ t, f t ∈ range j → t ∈ range i) : IsProperMap g := by
  have he : j ∘ g = f ∘ i := funext hc
  rw [isProperMap_iff_isCompact_preimage]
  constructor
  · exact hj.isInducing.continuous_iff.mpr (by rw [he]; exact hp.continuous.comp hi.continuous)
  · intro K hK
    rw [hi.isEmbedding.isCompact_iff]
    have heq : i '' (g ⁻¹' K) = f ⁻¹' (j '' K) := by
      ext t
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨g z, hz, hc z⟩
      · rintro ⟨b, hb, hbt⟩
        obtain ⟨z, rfl⟩ := hr t ⟨b, hbt⟩
        exact ⟨z, show g z ∈ K from (hj.injective (hbt.trans (hc z).symm)) ▸ hb, rfl⟩
    rw [heq]
    exact hp.isCompact_preimage (hK.image hj.continuous)

lemma rectangle_fibres (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hc : ∀ z, j (g z) = f (i z)) (hr : ∀ t, f t ∈ range j → t ∈ range i) (b : D) :
    ∃ e : Fibre g b ≃ₜ Fibre f (j b), ∀ z, (e z).val = i z.val := by
  let p : Fibre g b → Fibre f (j b) := fun z =>
    ⟨i z.val, (hc z.val).symm.trans (congrArg j z.property)⟩
  have hs : Function.Surjective p := by
    rintro ⟨t, ht⟩
    obtain ⟨z, rfl⟩ := hr t ⟨b, ht.symm⟩
    exact ⟨⟨z, hj.injective ((hc z).trans ht)⟩, rfl⟩
  have he : IsEmbedding p := by
    have hcomp : IsEmbedding (Subtype.val ∘ p) :=
      hi.isEmbedding.comp IsEmbedding.subtypeVal
    exact IsEmbedding.of_comp (Continuous.subtype_mk (hi.continuous.comp continuous_subtype_val) _)
      continuous_subtype_val hcomp
  exact ⟨(isHomeomorph_iff_isEmbedding_surjective.mpr ⟨he, hs⟩).homeomorph, fun _ => rfl⟩

end Rectangle

/-- Choose the transported fibre atlas. The inclusion is still a smooth
embedding, and the volume and modification witnesses transfer. -/
lemma restrict_fibre {n m : ℕ} {T : Type u} {B : Type v} {S D : Type}
    [TopologicalSpace T] [TopologicalSpace S]
    [ChartedSpace (Coordinates (n+m)) T]
    (i : OpenPartialHomeomorph S T) (hi : i.source = univ)
    {f : T → B} {g : S → D} {b : B} {d : D}
    (e : Fibre g d ≃ₜ Fibre f b) (he : ∀ z, (e z).val = i z.val)
    [ChartedSpace (Coordinates n) (Fibre f b)] [IsManifold (complexModel n) ω (Fibre f b)]
    (h : IsSmoothEmbedding (complexModel n) (complexModel (n+m)) ω
      (Subtype.val : Fibre f b → T)) :
    let _ := i.singletonChartedSpace hi
    let _ := ChartedSpace.comp (Coordinates (n+m)) T S
    ∃ (_ : ChartedSpace (Coordinates n) (Fibre g d)) (_ : IsManifold (complexModel n) ω (Fibre g d)),
      IsSmoothEmbedding (complexModel n) (complexModel (n+m)) ω
        (Subtype.val : Fibre g d → S) ∧
      (HasTrivialCanonicalBundle n (Fibre f b) → HasTrivialCanonicalBundle n (Fibre g d)) ∧
      (IsFujiki.{u,w} n (Fibre f b) ↔ IsFujiki.{0,0} n (Fibre g d)) := by
  let _ := i.singletonChartedSpace hi
  let _ := ChartedSpace.comp (Coordinates (n+m)) T S
  let _ := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let a := ChartedSpace.comp (Coordinates n) (Fibre f b) (Fibre g d)
  let c := by_equiv_manifold (𝕜 := ℂ) (E := Coordinates n) (s := ω) e
  refine ⟨a, c, ?_, by_equiv_volume e, ?_⟩
  · have him := ((isSmoothEmbedding_iff _ _ _ _).mp h).1
    apply (isSmoothEmbedding_iff _ _ _ _).mpr
    exact ⟨patch_immersion e.toOpenPartialHomeomorph i rfl hi
      (g := (Subtype.val : Fibre g d → S)) (fun z => (he z).symm) him, IsEmbedding.subtypeVal⟩
  · obtain ⟨h₁,h₂⟩ := by_equiv_smooth (𝕜 := ℂ) (E := Coordinates n) (s := ω) e
    let E : Fibre g d ≃ₘ^ω⟮complexModel n, complexModel n⟯ Fibre f b :=
      ⟨e.toEquiv, h₁, h₂⟩
    exact ⟨fun hf => resize_fujiki (fujiki_transport E.symm hf),
      fun hg => resize_fujiki (fujiki_transport E hg)⟩

/-- Use a small presentation near the marked fibre, then take the image
of the resulting open neighbourhood under the open base embedding. -/
lemma transfer_from_small
    (small :
    ∀ (n m : ℕ) (B : Type) (T : Type) [TopologicalSpace B] [TopologicalSpace T]
      [T2Space B] [T2Space T] [ChartedSpace (Coordinates m) B]
      [ChartedSpace (Coordinates (n + m)) T] [IsManifold (complexModel m) ω B]
      [IsManifold (complexModel (n + m)) ω T] (f : T → B) (b₀ : B)
      (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b))
      (h : HasInducedFibreCharts (m := m) f A),
      IsProperMap f → Function.Surjective f →
      IsSubmersion (complexModel (n + m)) (complexModel m) ω f →
      centralFibreHasTrivialCanonicalBundle f A b₀ h → fibreIsFujiki.{0,0,0} f A b₀ h →
      ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∀ b ∈ U, fibreIsFujiki.{0,0,0} f A b h) :
  ∀ (n m : ℕ) (B : Type v) (T : Type u) [TopologicalSpace B] [TopologicalSpace T]
    [T2Space B] [T2Space T] [ChartedSpace (Coordinates m) B]
    [ChartedSpace (Coordinates (n + m)) T] [IsManifold (complexModel m) ω B]
    [IsManifold (complexModel (n + m)) ω T] (f : T → B) (b₀ : B)
    (A : ∀ b : B, ChartedSpace (Coordinates n) (Fibre f b))
    (h : HasInducedFibreCharts (m := m) f A),
    IsProperMap f → Function.Surjective f →
    IsSubmersion (complexModel (n + m)) (complexModel m) ω f →
    centralFibreHasTrivialCanonicalBundle f A b₀ h → fibreIsFujiki.{u,v,w} f A b₀ h →
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∀ b ∈ U, fibreIsFujiki.{u,v,w} f A b h := by
  intro n m B T _ _ _ _ _ _ _ _ f b₀ A h hp hs hsub hk hf
  obtain ⟨V, hVo, hV, hsm, hpre⟩ := small_open (n := n) (m := m) hp b₀
  obtain ⟨D, tD, t₂D, j, hj, hjV, hej⟩ := present_open hVo ⟨b₀, hV⟩ hsm
  obtain ⟨t₀, ht⟩ := hs b₀
  have htV : t₀ ∈ f ⁻¹' V := show f t₀ ∈ V by rwa [ht]
  obtain ⟨S, tS, t₂S, i, hi, hiV, hei⟩ :=
    present_open (hVo.preimage hp.continuous) ⟨t₀, htV⟩ hpre
  have hir : range i = f ⁻¹' V := by
    rw [← hiV]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact i.map_source (by simp [hi])
    · intro hx
      exact ⟨_, i.right_inv hx⟩
  have hjr : range j = V := by
    rw [← hjV]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact j.map_source (by simp [hj])
    · intro hx
      exact ⟨_, j.right_inv hx⟩
  let g : S → D := fun z => j.symm (f (i z))
  have hc (z : S) : j (g z) = f (i z) := by
    apply j.right_inv
    rw [hjV]
    exact show i z ∈ f ⁻¹' V from hir ▸ mem_range_self z
  have hr (t : T) (hft : f t ∈ range j) : t ∈ range i := by
    rw [hir]
    exact hjr ▸ hft
  let _ := j.singletonChartedSpace hj
  let _ := i.singletonChartedSpace hi
  let _ := ChartedSpace.comp (Coordinates m) B D
  let _ := ChartedSpace.comp (Coordinates (n+m)) T S
  let _ := patch_manifold (n := m) j hj
  let _ := patch_manifold (n := n+m) i hi
  let _ := ChartedSpace.locallyCompactSpace (Coordinates m) D
  have hgp : IsProperMap g := proper_rectangle hei hej hp hc hr
  have hgs : Function.Surjective g := by
    intro d
    obtain ⟨t, ht'⟩ := hs (j d)
    obtain ⟨z, rfl⟩ := hr t ⟨d, ht'.symm⟩
    exact ⟨z, hej.injective ((hc z).trans ht')⟩
  have hgsub : IsSubmersion (complexModel (n+m)) (complexModel m) ω g :=
    patch_submersion i j hi hj hc hsub
  have hx (d : D) :
      ∃ (_ : ChartedSpace (Coordinates n) (Fibre g d)) (_ : IsManifold (complexModel n) ω (Fibre g d)),
        IsSmoothEmbedding (complexModel n) (complexModel (n+m)) ω
          (Subtype.val : Fibre g d → S) ∧
        (centralFibreHasTrivialCanonicalBundle f A (j d) h →
          HasTrivialCanonicalBundle n (Fibre g d)) ∧
        (fibreIsFujiki.{u,v,w} f A (j d) h ↔ IsFujiki.{0,0} n (Fibre g d)) := by
    obtain ⟨e, he⟩ := rectangle_fibres hei hej hc hr d
    let _ := A (j d)
    let _ := (h (j d)).1
    exact restrict_fibre (n := n) (m := m) i hi e he (h (j d)).2
  choose A' hM hE using hx
  have h' : HasInducedFibreCharts (m := m) g A' := fun d => ⟨hM d, (hE d).1⟩
  obtain ⟨d₀, hd⟩ := (show b₀ ∈ range j by rwa [hjr])
  rw [← hd] at hk hf ⊢
  obtain ⟨U, hU, hU₀, hUf⟩ :=
    small n m D S g d₀ A' h' hgp hgs hgsub ((hE d₀).2.1 hk) ((hE d₀).2.2.mp hf)
  refine ⟨j '' U, hej.isOpenMap U hU, mem_image_of_mem _ hU₀, ?_⟩
  rintro _ ⟨d, hd', rfl⟩
  exact (hE d).2.2.mpr (hUf d hd')

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_397111.main := by
  intro h₁ h₂ h₃ h₄
  exact transfer_from_small (small_result h₁ h₂ h₃ h₄)

end OMA.R_mo_397111_R1
