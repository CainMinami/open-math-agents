import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R1_H1_R1

-- Step PoincareConjecture.poincare_conjecture.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction PoincareConjecture.poincare_conjecture.R1.H3.R1.H1.R1
-- Credit: @luciusacarr
-- H2 := let Triangulates (X : Type) [TopologicalSpace X] : Prop :=     ∃ n : ℕ,       let E := EuclideanSpace ℝ (Fin n)       letI : DecidableEq E := Classical.decEq E       ∃ K : SimplicialComplex ℝ E,         let link (s : Finset E) := {t | t ∈ K.faces ∧ Disjoint s t ∧ s ∪ t ∈ K.faces}         let star (p : E) := {t | t ∈ K.faces ∧ {p} ∪ t ∈ K.faces}         let carrier (faces : Set (Finset E)) := ⋃ t ∈ faces, convexHull ℝ (t : Set E)         K.faces.Finite ∧         (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) ∧         (∀ t ∈ K.faces, t.card = 2 → IsConnected (carrier (link t))) ∧         (∀ t ∈ K.faces, t.card = 3 → ({q : E | {q} ∈ link t} : Set E).ncard = 2) ∧         (∀ p : E, {p} ∈ K.faces →           ∃ f : E → EuclideanSpace ℝ (Fin 3),             (∀ s ∈ star p, ∃ a : E →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3),               EqOn f a (convexHull ℝ (s : Set E))) ∧             InjOn f (carrier (star p)) ∧ (interior (f '' carrier (star p))).Nonempty) ∧         Nonempty (X ≃ₜ K.space)   ∀ (ι : Type) [Finite ι] (X : ι → Type) [∀ i, TopologicalSpace (X i)],     (∀ i, Triangulates (X i)) → Triangulates (Σ i, X i)

/-!
Finite disjoint unions of triangulated spaces are triangulated. The i-th complex is moved into the
product of all the components by `x ↦ (x, 1)` in slot i, so different components have disjoint
images. Faces, links, stars and vertex charts of the union are images of those of the components,
and the compact sigma type of the carriers embeds onto the union.
-/

noncomputable section

open Geometry Set

namespace OMAH2

variable {ι : Type} {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {φ : ∀ i, F i →ᴬ[ℝ] E}

lemma hull (i : ι) (s : Finset (F i)) :
    convexHull ℝ (s.image (φ i) : Set E) = φ i '' convexHull ℝ s := by
  rw [Finset.coe_image]; exact ((φ i).toAffineMap.image_convexHull _).symm

variable [∀ i, DecidableEq (F i)]

def cplx (sep : ∀ i j x y, φ i x = φ j y → i = j) (inj : ∀ i, Function.Injective (φ i))
    (K : ∀ i, SimplicialComplex ℝ (F i)) : SimplicialComplex ℝ E where
  faces := ⋃ i, Finset.image (φ i) '' (K i).faces
  isRelLowerSet_faces := by
    rintro _ ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩
    refine ⟨((K i).nonempty_of_mem_faces ht).image _, fun u hu hne => ?_⟩
    obtain ⟨u', hu', rfl⟩ := Finset.subset_image_iff.1 hu
    exact mem_iUnion.2 ⟨i, u', (K i).down_closed ht hu' (by simpa using hne), rfl⟩
  indep := by
    rintro _ ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩
    exact (((K i).indep ht).map' (φ i).toAffineMap (inj i)).range.mono (by simp [range_comp])
  inter_subset_convexHull := by
    rintro _ _ ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩ ⟨_, ⟨j, rfl⟩, t', ht', rfl⟩ y ⟨h1, h2⟩
    rw [hull] at h1 h2
    obtain ⟨x, hx, rfl⟩ := h1
    obtain ⟨x', hx', h⟩ := h2
    obtain rfl := sep _ _ _ _ h
    obtain rfl := inj _ h
    rw [← Finset.coe_inter, ← Finset.image_inter _ _ (inj _), hull, Finset.coe_inter]
    exact mem_image_of_mem _ ((K _).inter_subset_convexHull ht ht' ⟨hx, hx'⟩)

variable {K : ∀ i, SimplicialComplex ℝ (F i)} {sep : ∀ i j x y, φ i x = φ j y → i = j}
  {inj : ∀ i, Function.Injective (φ i)}

lemma pull {i x} {f : Finset E} (hf : f ∈ (cplx sep inj K).faces) (hx : φ i x ∈ f) :
    ∃ t ∈ (K i).faces, t.image (φ i) = f := by
  obtain ⟨_, ⟨j, rfl⟩, t, ht, rfl⟩ := hf
  obtain ⟨y, -, h⟩ := Finset.mem_image.1 hx
  obtain rfl := sep _ _ _ _ h
  exact ⟨t, ht, rfl⟩

lemma mem_iff {i} {u : Finset (F i)} : u.image (φ i) ∈ (cplx sep inj K).faces ↔ u ∈ (K i).faces := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, u, h, rfl⟩⟩
  obtain ⟨y, hy⟩ := (cplx sep inj K).nonempty_of_mem_faces h
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨t, ht, e⟩ := pull h hy
  rwa [← Finset.image_injective (inj i) e]

lemma img {i} {s : Finset (F i)} (hs : s.Nonempty) {S : Set (Finset E)}
    (hS : ∀ u ∈ S, s.image (φ i) ∪ u ∈ (cplx sep inj K).faces) :
    Finset.image (φ i) '' (Finset.image (φ i) ⁻¹' S) = S := by
  refine image_preimage_eq_of_subset fun u hu => ?_
  obtain ⟨x, hx⟩ := hs
  obtain ⟨w, -, hw⟩ := pull (hS u hu) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  obtain ⟨u', -, rfl⟩ := Finset.subset_image_iff.1 (hw ▸ Finset.subset_union_right : u ⊆ _)
  exact ⟨u', rfl⟩

end OMAH2

open OMAH2 in
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R1_H1_R1.H2 := by
  classical
  intro ι _ X _ h
  choose n K a b c d e f using h
  let : ∀ m, DecidableEq (EuclideanSpace ℝ (Fin m)) := fun _ => Classical.decEq _
  let := Fintype.ofFinite ι
  let T := toEuclidean (E := ∀ i, EuclideanSpace ℝ (Fin (n i)) × ℝ)
  let φ i := (T.toContinuousLinearMap ∘L .single ℝ _ i).toContinuousAffineMap.comp
    ((ContinuousAffineMap.id ℝ (EuclideanSpace ℝ (Fin (n i)))).prod (.const ℝ _ (1 : ℝ)))
  let ψ i := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n i))) ℝ ∘L .proj i ∘L
    T.symm.toContinuousLinearMap).toContinuousAffineMap
  have left : ∀ i x, ψ i (φ i x) = x := fun i x => by simp [φ, ψ]
  have inj i : Function.Injective (φ i) := Function.LeftInverse.injective (left i)
  have sep : ∀ i j x y, φ i x = φ j y → i = j := fun i j x y h => by
    by_contra hij
    simpa [hij] using congrArg (fun z => (z i).2) (T.injective h)
  have lk i (t) (ht : t ∈ (K i).faces) :
      {u | u ∈ (cplx sep inj K).faces ∧ Disjoint (t.image (φ i)) u ∧ t.image (φ i) ∪ u ∈ (cplx sep inj K).faces} =
        Finset.image (φ i) '' {u | u ∈ (K i).faces ∧ Disjoint t u ∧ t ∪ u ∈ (K i).faces} := by
    refine (img ((K i).nonempty_of_mem_faces ht) (sep := sep) (inj := inj) (K := K) fun u h => ?_).symm.trans ?_
    · exact h.2.2
    · congr 1; ext u
      simp [mem_iff, ← Finset.image_union, Finset.disjoint_image (inj i)]
  have st i (x : EuclideanSpace ℝ (Fin (n i))) :
      {u | u ∈ (cplx sep inj K).faces ∧ {φ i x} ∪ u ∈ (cplx sep inj K).faces} =
        Finset.image (φ i) '' {u | u ∈ (K i).faces ∧ {x} ∪ u ∈ (K i).faces} := by
    refine (img (Finset.singleton_nonempty x) (sep := sep) (inj := inj) (K := K) fun u h => ?_).symm.trans ?_
    · simpa using h.2
    · congr 1; ext u
      simp [mem_iff, ← Finset.image_insert]
  refine ⟨_, cplx sep inj K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact finite_iUnion fun i => (a i).image _
  · rintro _ ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩
    obtain ⟨u, hu, htu, hc⟩ := b i t ht
    exact ⟨_, mem_iff.2 hu, Finset.image_subset_image htu,
      by rwa [Finset.card_image_of_injective _ (inj i)]⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩ hc
    simp only [lk i t ht, biUnion_image, hull, ← image_iUnion₂]
    exact (c i t ht (by rwa [Finset.card_image_of_injective _ (inj i)] at hc)).image _
      (φ i).continuous.continuousOn
  · rintro _ ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩ hc
    have : {q | {q} ∈ Finset.image (φ i) '' {u | u ∈ (K i).faces ∧ Disjoint t u ∧ t ∪ u ∈ (K i).faces}}
        = φ i '' {q | {q} ∈ (K i).faces ∧ Disjoint t {q} ∧ t ∪ {q} ∈ (K i).faces} := by
      ext q
      constructor
      · rintro ⟨u, hu, h⟩
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (h ▸ Finset.mem_singleton_self q)
        obtain rfl := Finset.image_injective (inj i) (h.trans (Finset.image_singleton _ _).symm)
        exact ⟨x, hu, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨{x}, hx, Finset.image_singleton _ _⟩
    simp only [lk i t ht, this, ncard_image_of_injective _ (inj i)]
    exact d i t ht (by rwa [Finset.card_image_of_injective _ (inj i)] at hc)
  · rintro p ⟨_, ⟨i, rfl⟩, t, ht, h⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (h ▸ Finset.mem_singleton_self p)
    obtain rfl := Finset.image_injective (inj i) (h.trans (Finset.image_singleton _ _).symm)
    obtain ⟨g, h1, h2, h3⟩ := e i x ht
    refine ⟨fun y => g (ψ i y), ?_, ?_, ?_⟩
    · simp only [st]
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨A, hA⟩ := h1 s hs
      refine ⟨A.comp (ψ i), ?_⟩
      rw [hull]
      rintro _ ⟨z, hz, rfl⟩
      simpa [left] using hA hz
    · simp only [st, biUnion_image, hull, ← image_iUnion₂]
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
      simp only [left] at h
      rw [h2 hy hz h]
    · simpa only [st, biUnion_image, hull, ← image_iUnion₂, image_image, left] using h3
  · have : ∀ i, CompactSpace (K i).space := fun i => isCompact_iff_compactSpace.1
      ((a i).isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
    have := fun i => (f i).some.symm.compactSpace
    let g (p : Σ i, X i) := φ p.1 ((f p.1).some p.2)
    have hg : Continuous g := continuous_sigma fun i =>
      (φ i).continuous.comp (continuous_subtype_val.comp (f i).some.continuous)
    have gi : Function.Injective g := by
      rintro ⟨i, x⟩ ⟨j, y⟩ h
      obtain rfl := sep _ _ _ _ h
      exact congrArg _ ((f i).some.injective (Subtype.ext (inj i h)))
    have : range g = (cplx sep inj K).space := by
      simp only [SimplicialComplex.space, cplx, biUnion_iUnion, biUnion_image, hull, ← image_iUnion₂,
        range_sigma_eq_iUnion_range]
      exact iUnion_congr fun i => by
        rw [show (fun x => g ⟨i, x⟩) = φ i ∘ Subtype.val ∘ (f i).some from rfl,
          range_comp, (f i).some.surjective.range_comp, Subtype.range_coe]
        rfl
    exact ⟨(hg.isClosedEmbedding gi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr this)⟩

end
