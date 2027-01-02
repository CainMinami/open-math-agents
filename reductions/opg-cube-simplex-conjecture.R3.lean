import OMAStatements.S_opg_cube_simplex_conjecture

-- Reduction opg-cube-simplex-conjecture.R3 of Cube-Simplex conjecture
-- Credit: @MonMothma1ABY

-- H1 and H2 ask for upper bounds on vertex counts. The proof turns
-- these bounds into simplex faces and candidates for cube recognition.
--
-- The key geometric step is separated. Fix a proper face A, and choose
-- the vertex v closest to its supporting hyperplane among those outside A.
-- Maximizing the ties within A for a form with strict peak v gives M.
-- Tilting gives the exposed pyramid with apex v over M. Expanding the
-- peak with the gaps on M fixed gives a disjoint face B with
-- dim B + dim M + 1 at least the dimension of the polytope.
--
-- Take A to be a facet. If every face of dimension at least r has an
-- m-simplex face, then either we can extend one in M by the apex or
-- A and B are disjoint faces of codimension at most r. Counting their
-- vertices inductively proves doubling. The lemma few_vertices_simplex
-- is an unconditional consequence. The m = r = 1
-- specialization gives the vertex bound without triangles and the
-- opposite facet partitions used in the last, local recognition step.
--
-- For comparison see G. Blind and R. Blind, Convex polytopes without
-- triangular faces, Israel J. Math. 71 (1990), 129-134, and Theorem 2.2
-- in De Loera, Fang, Guo, Lu and Zheng, arXiv:2609.00397.

namespace OMA.R_opg_cube_simplex_conjecture_R3

open OMA.S_opg_cube_simplex_conjecture

variable {n : ℕ}

private lemma hull_dim (S : Set (EuclideanSpace ℝ (Fin n))) :
    dim (convexHull ℝ S) = dim S := by
  unfold dim
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

private lemma dense_basis (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) :
    ∃ B : Finset (EuclideanSpace ℝ (Fin n)), B ⊆ S ∧
      affineSpan ℝ (B : Set (EuclideanSpace ℝ (Fin n))) = affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ∧
      B.card = dim (S : Set (EuclideanSpace ℝ (Fin n))) + 1 := by
  classical
  obtain ⟨A, hs, ha, hi⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin n)) (S : Set (EuclideanSpace ℝ (Fin n)))
  have hA := S.finite_toSet.subset hs
  let := hA.fintype
  have hAn : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, AffineSubspace.span_empty] at ha
    obtain ⟨x,hx⟩ := hS
    have hax := subset_affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin n))) (show x ∈ (S : Set (EuclideanSpace ℝ (Fin n))) from hx)
    rw [← ha] at hax
    exact hax
  let : Nonempty A := hAn.to_subtype
  refine ⟨hA.toFinset, ?_, ?_, ?_⟩
  · simpa using hs
  · simpa using ha
  · have h := hi.finrank_vectorSpan_add_one
    rw [Subtype.range_coe, ← direction_affineSpan, ha, direction_affineSpan] at h
    simpa [dim] using h.symm

private lemma exposed_slice (S T : Finset (EuclideanSpace ℝ (Fin n)))
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (hub : ∀ y ∈ S, f y ≤ c) (ht : ∀ y, y ∈ T ↔ y ∈ S ∧ f y = c) :
    IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  have sub : (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) := fun y hy => ((ht y).mp hy).1
  have upper : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ {y | f y ≤ c} :=
    convexHull_min (fun y hy => hub y hy) (convex_halfSpace_le f.toLinearMap.isLinear c)
  have eq : convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ {y | f y = c} :=
    convexHull_min (fun y hy => ((ht y).mp hy).2) (convex_hyperplane f.toLinearMap.isLinear c)
  rintro ⟨z,hz⟩
  refine ⟨f, Set.ext fun y => ?_⟩
  constructor
  · intro hy
    exact ⟨convexHull_mono sub hy, fun u hu => (show f u ≤ c from upper hu).trans
      (show f y = c from eq hy).ge⟩
  · rintro ⟨hy,hm⟩
    have fy := le_antisymm (show f y ≤ c from upper hy)
      ((show f z = c from eq hz).ge.trans (hm z (convexHull_mono sub hz)))
    obtain ⟨w, hn, ho, hw⟩ := Finset.mem_convexHull'.mp hy
    have he : ∑ u ∈ S, w u * f u = ∑ u ∈ S, w u * c := by
      rw [← Finset.sum_mul, ho, one_mul, ← fy, ← hw, map_sum]
      simp
    have zero : ∀ u ∈ S, u ∉ T → w u = 0 := by
      intro u hu h
      by_contra ne
      exact (ne_of_lt (Finset.sum_lt_sum
        (fun v hv => mul_le_mul_of_nonneg_left (hub v hv) (hn v hv))
        ⟨u, hu, mul_lt_mul_of_pos_left ((hub u hu).lt_of_ne
          (fun e => h ((ht u).mpr ⟨hu,e⟩))) ((hn u hu).lt_of_ne (Ne.symm ne))⟩)) he
    have sub' : T ⊆ S := sub
    refine Finset.mem_convexHull'.mpr ⟨w, fun u hu => hn u (sub' hu), ?_, ?_⟩
    · exact (Finset.sum_subset sub' zero).trans ho
    · exact (Finset.sum_subset sub' (fun u hu hn' => by rw [zero u hu hn', zero_smul])).trans hw

private lemma pivot (S T : Finset (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (f g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (D : ℝ)
    (hf : ∀ y ∈ S, f y ≤ f x + D)
    (ht : ∀ y, y ∈ T ↔ y ∈ S ∧ f y = f x + D)
    (hg : ∀ y ∈ T, g y = g x) (hz : ∃ z ∈ S, g x < g z) :
    ∃ f' : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ y ∈ S, f' y ≤ f' x + D) ∧
      (∀ y ∈ T, f' y = f' x + D) ∧ (∃ z ∈ S, z ∉ T ∧ f' z = f' x + D) ∧
      ∃ a : ℝ, 0 ≤ a ∧ ∀ y, f' y = f y + a * g y := by
  classical
  let U := S.filter (fun y => g x < g y)
  let q := fun y => (f x + D - f y) / (g y - g x)
  obtain ⟨z, hzs, hz⟩ := hz
  obtain ⟨u, hu, hmin⟩ := U.exists_min_image q ⟨z, Finset.mem_filter.mpr ⟨hzs,hz⟩⟩
  obtain ⟨hus, hgu⟩ := Finset.mem_filter.mp hu
  have hq : 0 ≤ q u := div_nonneg (sub_nonneg.mpr (hf u hus)) (sub_nonneg.mpr hgu.le)
  let f' : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := f + q u • g
  have eval (y) : f' y = f y + q u * g y := rfl
  refine ⟨f', ?_, ?_, ⟨u, hus, fun h => hgu.ne (hg u h).symm, ?_⟩, q u, hq, eval⟩
  · intro y hy
    rw [eval, eval]
    rcases lt_or_ge (g x) (g y) with h | h
    · have h' := (le_div_iff₀ (sub_pos.mpr h)).mp
        (show q u ≤ (f x + D - f y) / (g y - g x) from
          hmin y (Finset.mem_filter.mpr ⟨hy,h⟩))
      linarith only [h']
    · linarith only [mul_le_mul_of_nonneg_left h hq, hf y hy]
  · intro y hy
    rw [eval, eval, hg y hy, ((ht y).mp hy).2]
    ring
  · rw [eval, eval]
    have e : q u * (g u - g x) = f x + D - f u := div_mul_cancel₀ _ (sub_pos.mpr hgu).ne'
    linarith only [e]

private lemma positive_mod (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) (h : w ∉ W) :
    ∃ g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), W ≤ g.toLinearMap.ker ∧ 0 < g w := by
  obtain ⟨g₀,hz₀,hg₀⟩ := Submodule.exists_le_ker_of_notMem h
  rcases hz₀.lt_or_gt with hneg|hpos
  · refine ⟨(-g₀).toContinuousLinearMap, ?_, neg_pos.mpr hneg⟩
    intro v hv
    change -g₀ v = 0
    rw [show g₀ v = 0 from hg₀ hv, neg_zero]
  · exact ⟨g₀.toContinuousLinearMap,hg₀,hpos⟩

private lemma saturated (S : Finset (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)), ∃ f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ y ∈ S, f y ≤ f x + 1) ∧ (∀ y, y ∈ T ↔ y ∈ S ∧ f y = f x + 1) ∧
      vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ≤ vectorSpan ℝ (insert x (T : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  let C := S.powerset.filter fun T => ∃ f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
    (∀ y ∈ S, f y ≤ f x + 1) ∧ (∀ y, y ∈ T ↔ y ∈ S ∧ f y = f x + 1)
  have hC : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      0, by simp, by simp⟩⟩
  obtain ⟨T,ht,hmax⟩ := C.exists_max_image Finset.card hC
  obtain ⟨-,f,hf,hT⟩ := Finset.mem_filter.mp ht
  refine ⟨T,f,hf,hT,?_⟩
  let W := vectorSpan ℝ (insert x (T : Set (EuclideanSpace ℝ (Fin n))))
  suffices h : ∀ y ∈ S, y - x ∈ W by
    by_cases hn : S.Nonempty
    · obtain ⟨a,ha⟩ := hn
      rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ (S : Set (EuclideanSpace ℝ (Fin n))) from ha)]
      apply Submodule.span_le.mpr
      rintro _ ⟨b,hb,rfl⟩
      change b - a ∈ W
      simpa only [sub_sub_sub_cancel_right] using W.sub_mem (h b hb) (h a ha)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn, vectorSpan_empty]
  intro z hz
  by_contra h
  obtain ⟨g,hg,hgz⟩ := positive_mod W (z - x) h
  have gT : ∀ y ∈ T, g y = g x := by
    intro y hy
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hg (vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem x hy) (Set.mem_insert _ _))
  have gz : g x < g z := by
    rw [map_sub] at hgz
    exact sub_pos.mp hgz
  obtain ⟨f', hf', hT', ⟨u, hu, hut, hu'⟩, -⟩ := pivot S T x f g 1 hf hT gT ⟨z,hz,gz⟩
  let U := S.filter (fun y => f' y = f' x + 1)
  have Uc : U ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), f', hf', fun _ => Finset.mem_filter⟩
  apply (hmax U Uc).not_gt
  exact Finset.card_lt_card ⟨fun y hy => Finset.mem_filter.mpr ⟨((hT y).mp hy).1, hT' y hy⟩,
    fun h => hut (h (Finset.mem_filter.mpr ⟨hu,hu'⟩))⟩

private lemma pos_ne (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hp : 0 < dim (S : Set (EuclideanSpace ℝ (Fin n)))) : S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty] at hp
  rw [dim, vectorSpan_empty, finrank_bot] at hp
  omega

private lemma drop (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hp : 1 < dim (S : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)),
      T ⊆ S ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) ∧
      dim (T : Set (EuclideanSpace ℝ (Fin n))) + 1 = dim (S : Set (EuclideanSpace ℝ (Fin n))) ∧ T.card < S.card ∧
      (dim (S : Set (EuclideanSpace ℝ (Fin n))) + 1 < S.card → T.card + 2 ≤ S.card) ∧
      ∃ (f : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (c : ℝ),
        (∀ y ∈ S, f y ≤ c) ∧ (∀ y, y ∈ T ↔ y ∈ S ∧ f y = c) := by
  classical
  have hS := pos_ne S (by omega)
  obtain ⟨B, hb, he, hc⟩ := dense_basis S hS
  obtain ⟨x,hx,hxB⟩ : ∃ x ∈ S, dim (S : Set (EuclideanSpace ℝ (Fin n))) + 1 < S.card → x ∉ B := by
    by_cases ht : dim (S : Set (EuclideanSpace ℝ (Fin n))) + 1 < S.card
    · have hn : ¬ S ⊆ B := fun h => (show B.card < S.card by omega).not_ge (Finset.card_le_card h)
      obtain ⟨x,hx,hu⟩ := Finset.not_subset.mp hn
      exact ⟨x,hx,fun _ => hu⟩
    · obtain ⟨x,hx⟩ := hS
      exact ⟨x,hx,fun h => (ht h).elim⟩
  obtain ⟨T,f,hf,ht,hspan⟩ := saturated S x
  have hsub : T ⊆ S := fun y hy => ((ht y).mp hy).1
  have hxt : x ∉ T := fun h => by linarith only [((ht x).mp h).2]
  have hle : dim (S : Set (EuclideanSpace ℝ (Fin n))) ≤ dim (T : Set (EuclideanSpace ℝ (Fin n))) + 1 :=
    (Submodule.finrank_mono hspan).trans (finrank_vectorSpan_insert_le_set ℝ (T : Set (EuclideanSpace ℝ (Fin n))) x)
  have hT := pos_ne T (by omega)
  have lt : dim (T : Set (EuclideanSpace ℝ (Fin n))) < dim (S : Set (EuclideanSpace ℝ (Fin n))) := by
    by_contra! h
    have eq : vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin n))) = vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin n))) :=
      Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ (show (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) from hsub)) h
    obtain ⟨y,hy⟩ := hT
    have ker : vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin n))) ≤ LinearMap.ker f.toLinearMap := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (show y ∈ (T : Set (EuclideanSpace ℝ (Fin n))) from hy)]
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz,rfl⟩
      change f (z - y) = 0
      rw [map_sub, ((ht z).mp hz).2, ((ht y).mp hy).2, sub_self]
    rw [eq] at ker
    have e : f (y - x) = 0 :=
      ker (vsub_mem_vectorSpan ℝ (show y ∈ (S : Set (EuclideanSpace ℝ (Fin n))) from hsub hy) hx)
    rw [map_sub] at e
    linarith only [e, ((ht y).mp hy).2]
  have cardlt : T.card < S.card := Finset.card_lt_card ⟨hsub,fun h => hxt (h hx)⟩
  refine ⟨T, hsub, exposed_slice S T f (f x + 1) hf ht, by omega, cardlt, ?_, f, f x + 1, hf, ht⟩
  intro h
  by_contra! h'
  have heq : insert x T = S := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hx hsub) (by rw [Finset.card_insert_of_notMem hxt]; omega)
  have subB : B ⊆ T := by
    intro y hy
    have hys := hb hy
    rw [← heq, Finset.mem_insert] at hys
    exact hys.resolve_left (fun e => hxB h (e ▸ hy))
  have hle' : dim (B : Set (EuclideanSpace ℝ (Fin n))) ≤ dim (T : Set (EuclideanSpace ℝ (Fin n))) :=
    Submodule.finrank_mono (vectorSpan_mono ℝ (show (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ (T : Set (EuclideanSpace ℝ (Fin n))) from subB))
  unfold dim at hle'
  rw [← direction_affineSpan, he, direction_affineSpan] at hle'
  exact lt.not_ge hle'

private lemma vertices (S : Finset (EuclideanSpace ℝ (Fin n))) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)), T ⊆ S ∧
      (T : Set (EuclideanSpace ℝ (Fin n))) = Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) ∧
      convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  have sub : P.extremePoints ℝ ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) := extremePoints_convexHull_subset
  have hf := S.finite_toSet.subset sub
  have hc : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  refine ⟨hf.toFinset, ?_, hf.coe_toFinset, ?_⟩
  · intro x hx
    exact sub (hf.mem_toFinset.mp hx)
  · rw [hf.coe_toFinset, ← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact closure_convexHull_extremePoints hc (convex_convexHull ℝ _)

-- Face transitivity from reductions/opg-cube-simplex-conjecture.R2.lean, credit @TheBeems.
private lemma lift_exposed {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    {F G : Set (EuclideanSpace ℝ (Fin n))}
    (hf : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F)
    (hg : IsExposed ℝ F G) :
    IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G := by
  classical
  intro hne
  obtain ⟨x, hx⟩ := hne
  let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  have hxf : x ∈ F := hg.subset hx
  have hxp : x ∈ P := hf.subset hxf
  obtain ⟨f, ef⟩ := hf ⟨x, hxf⟩
  obtain ⟨g, eg⟩ := hg ⟨x, hx⟩
  have fm : ∀ y ∈ P, f y ≤ f x := by
    rw [ef] at hxf
    exact hxf.2
  have gm : ∀ y ∈ F, g y ≤ g x := by
    rw [eg] at hx
    exact hx.2
  have face (y) (hy : y ∈ P) (h : f x ≤ f y) : y ∈ F := by
    rw [ef]
    exact ⟨hy, fun z hz => (fm z hz).trans h⟩
  obtain ⟨c, hc⟩ := (S.finite_toSet.image (fun y => (g y - g x) / (f x - f y))).bddAbove
  let l : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := c • f + g
  have leval (y) : l y = c * f y + g y := rfl
  have upper : ∀ y ∈ P, l y ≤ l x := by
    have cv : Convex ℝ {y | l y ≤ l x} :=
      convex_halfSpace_le l.toLinearMap.isLinear (l x)
    have sub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ {y | l y ≤ l x} := by
      intro y hy
      have hyp : y ∈ P := subset_convexHull ℝ _ hy
      change l y ≤ l x
      rw [leval, leval]
      rcases (fm y hyp).lt_or_eq with h | h
      · have bound : (g y - g x) / (f x - f y) ≤ c := hc ⟨y, hy, rfl⟩
        have hh := (div_le_iff₀ (sub_pos.mpr h)).mp bound
        linarith only [hh]
      · rw [h]
        linarith only [gm y (face y hyp h.ge)]
    exact fun _ hy => convexHull_min sub cv hy
  refine ⟨l + f, ?_⟩
  ext y
  change y ∈ G ↔ y ∈ P ∧ ∀ z ∈ P, l z + f z ≤ l y + f y
  constructor
  · intro hy
    have hyf := hg.subset hy
    have hyp : y ∈ P := hf.subset hyf
    have fe : f y = f x := by
      rw [ef] at hyf
      exact le_antisymm (fm y hyp) (hyf.2 x hxp)
    have ge : g y = g x := by
      rw [eg] at hy
      exact le_antisymm (gm y hyf) (hy.2 x hxf)
    refine ⟨hyp, fun z hz => ?_⟩
    have eq : l y = l x := by rw [leval, leval, fe, ge]
    rw [eq, fe]
    exact add_le_add (upper z hz) (fm z hz)
  · rintro ⟨hy, high⟩
    have atx := high x hxp
    have fe : f y = f x := le_antisymm (fm y hy) (by linarith only [atx, upper y hy])
    have ge : g x ≤ g y := by
      rw [leval, leval, fe] at atx
      linarith only [atx]
    rw [eg]
    exact ⟨face y hy fe.ge, fun z hz => (gm z hz).trans ge⟩

-- The sparse simplex estimate is Kalai's bound, with a direct supporting-plane proof.
private lemma sparse (k : ℕ) (hk : 0 < k) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hd : k ≤ dim (S : Set (EuclideanSpace ℝ (Fin n)))) (hv : S.card + k ≤ 2 * dim (S : Set (EuclideanSpace ℝ (Fin n))) + 1) :
    ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F ∧ dim F = k ∧
      (Set.extremePoints ℝ F).ncard = k + 1 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : dim (S : Set (EuclideanSpace ℝ (Fin n))) = k
    · let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
      have d : dim P = k := (hull_dim _).trans he
      obtain ⟨T,hs,ht,hp⟩ := vertices S
      have d' : dim (T : Set (EuclideanSpace ℝ (Fin n))) = k := by rwa [← hull_dim, hp, hull_dim]
      have hT := pos_ne T (by omega)
      obtain ⟨B,hb,-,hc⟩ := dense_basis T hT
      obtain ⟨x,hx⟩ := hT
      refine ⟨P,⟨x,subset_convexHull ℝ _ (show x ∈ (S : Set (EuclideanSpace ℝ (Fin n))) from hs hx)⟩,
        fun _ => ⟨0,by ext y; simp [P]⟩, d, ?_⟩
      change (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))).ncard = k + 1
      rw [← ht, Set.ncard_coe_finset]
      have := Finset.card_le_card hb
      have := Finset.card_le_card hs
      omega
    · obtain ⟨T, hsub, hf, ht, hlt, hsmall, -⟩ := drop S (by omega)
      have hsize : T.card + k ≤ 2 * dim (T : Set (EuclideanSpace ℝ (Fin n))) + 1 := by
        by_cases h' : dim (S : Set (EuclideanSpace ℝ (Fin n))) + 1 < S.card
        · have := hsmall h'
          omega
        · omega
      obtain ⟨F,hn,hf',hd',hv'⟩ := ih T ⟨hsub,fun h => hlt.not_ge (Finset.card_le_card h)⟩
        (by omega) hsize
      exact ⟨F, hn, lift_exposed S hf hf', hd', hv'⟩

private lemma face_vertices (S : Finset (EuclideanSpace ℝ (Fin n)))
    {F : Set (EuclideanSpace ℝ (Fin n))} (_hne : F.Nonempty)
    (he : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)),
      (T : Set (EuclideanSpace ℝ (Fin n))) = Set.extremePoints ℝ F ∧ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) = F := by
  classical
  have hf : (Set.extremePoints ℝ F).Finite :=
    S.finite_toSet.subset (he.isExtreme.extremePoints_subset_extremePoints.trans
      extremePoints_convexHull_subset)
  have hc : IsCompact F := he.isCompact (S.finite_toSet.isCompact_convexHull ℝ)
  have hv : Convex ℝ F := he.convex (convex_convexHull ℝ _)
  refine ⟨hf.toFinset, hf.coe_toFinset, ?_⟩
  rw [hf.coe_toFinset, ← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints hc hv

private lemma line_bound (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hd : dim (S : Set (EuclideanSpace ℝ (Fin n))) = 1) :
    (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))).ncard ≤ 2 := by
  classical
  have hS := pos_ne S (by omega)
  have hn : ¬ (S : Set (EuclideanSpace ℝ (Fin n))).Subsingleton := by
    intro h
    rw [dim, vectorSpan_of_subsingleton ℝ h, finrank_bot] at hd
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Set.not_subsingleton_iff.mp hn
  obtain ⟨g, hne, -⟩ := Submodule.exists_le_ker_of_notMem
    (show a - b ∉ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) from
      fun h => hab (sub_eq_zero.mp (by simpa using h)))
  obtain ⟨x,hx,hmin⟩ := S.exists_min_image g hS
  obtain ⟨y,hy,hmax⟩ := S.exists_max_image g hS
  rw [map_sub] at hne
  have lt : g x < g y := by
    by_contra! he
    exact hne (by linarith only [hmin a ha,hmin b hb,hmax a ha,hmax b hb,he])
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (fun e => lt.ne (congrArg g e.symm))
  have span : Submodule.span ℝ ({y-x} : Set (EuclideanSpace ℝ (Fin n))) = vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin n))) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
    · rintro w (rfl : w = y - x)
      exact vsub_mem_vectorSpan ℝ hy hx
    · rw [finrank_span_singleton hyx]
      exact hd.le
  let T := ({x,y} : Finset (EuclideanSpace ℝ (Fin n)))
  have sub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) := by
    intro z hz
    have hz' : z - x ∈ Submodule.span ℝ ({y - x} : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [span]
      exact vsub_mem_vectorSpan ℝ hz hx
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz'
    have he : t * (g y - g x) = g z - g x := by
      simpa [map_sub] using congrArg g ht
    have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr (hmin z hz)).trans he.ge) (sub_pos.mpr lt)
    have ht1 : t ≤ 1 := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr lt)
      rw [one_mul, he]
      linarith only [hmax z hz]
    have h := convex_convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) (subset_convexHull ℝ _ (show x ∈ (T : Set (EuclideanSpace ℝ (Fin n))) by simp [T]))
      (subset_convexHull ℝ _ (show y ∈ (T : Set (EuclideanSpace ℝ (Fin n))) by simp [T])) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have e : (1-t) • x + t • y = z := by
      rw [sub_smul, one_smul]
      rw [smul_sub] at ht
      exact (show x - t • x + t • y = x + (t • y - t • x) by abel).trans
        (by rw [ht]; abel)
    rwa [e] at h
  have eq : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) :=
    Set.Subset.antisymm (convexHull_min sub (convex_convexHull ℝ _))
      (convexHull_mono (by
        intro z hz
        simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy))
  rw [eq]
  refine (Set.ncard_le_ncard extremePoints_convexHull_subset T.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  exact (Finset.card_insert_le _ _).trans (by simp)

private lemma edge (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hd : 1 ≤ dim (S : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F ∧
      dim F = 1 ∧ (Set.extremePoints ℝ F).ncard ≤ 2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hd.eq_or_lt with h | h
    · obtain ⟨x,hx⟩ := pos_ne S hd
      exact ⟨_, ⟨x,subset_convexHull ℝ _ (show x ∈ (S : Set (EuclideanSpace ℝ (Fin n))) from hx)⟩, IsExposed.refl _,
        (hull_dim _).trans h.symm, line_bound S h.symm⟩
    · obtain ⟨T,ht,hf,he,hl,-⟩ := drop S h
      obtain ⟨F,hn,hg,hg',hc⟩ := ih T ⟨ht, fun he => hl.not_ge (Finset.card_le_card he)⟩ (by omega)
      exact ⟨F,hn,lift_exposed S hf hg,hg',hc⟩

private lemma sparse_face (S : Finset (EuclideanSpace ℝ (Fin n)))
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    (he : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G)
    (k : ℕ) (hk : 0 < k) (hd : k ≤ dim G)
    (hv : (Set.extremePoints ℝ G).ncard + k ≤ 2 * dim G + 1) :
    ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F ∧ dim F = k ∧
      (Set.extremePoints ℝ F).ncard = k + 1 := by
  obtain ⟨T, ht, eh⟩ := face_vertices S hG he
  have ed : dim (T : Set (EuclideanSpace ℝ (Fin n))) = dim G := (hull_dim _).symm.trans (congrArg dim eh)
  rw [← ht, Set.ncard_coe_finset, ← ed] at hv
  obtain ⟨F, hn, hf, hf', hc⟩ := sparse k hk T (hd.trans ed.ge) hv
  rw [eh] at hf
  exact ⟨F, hn, lift_exposed S he hf, hf', hc⟩

private lemma sharp (S : Finset (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), ∀ y ∈ S, y ≠ x → g y < g x := by
  classical
  let T := S.erase x
  have hn : x ∉ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) := by
    intro h
    have sub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) := by
      intro y hy
      by_cases e : y = x
      · rwa [e]
      exact subset_convexHull ℝ _ (show y ∈ (T : Set (EuclideanSpace ℝ (Fin n))) from Finset.mem_erase.mpr ⟨e,hy⟩)
    have eq : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) :=
      Set.Subset.antisymm (convexHull_min sub (convex_convexHull ℝ _))
        (convexHull_mono (show (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) from Finset.erase_subset _ _))
    rw [eq] at hx
    exact (Finset.notMem_erase x S) (extremePoints_convexHull_subset hx)
  obtain ⟨g,c,hc,hg⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (T.finite_toSet.isCompact_convexHull ℝ).isClosed hn
  exact ⟨g,fun y hy he => (hc y (subset_convexHull ℝ _ (show y ∈ (T : Set (EuclideanSpace ℝ (Fin n))) from
    Finset.mem_erase.mpr ⟨he,hy⟩))).trans hg⟩

-- Keep a common positive gap at M while increasing the set of maximizers.
private lemma expand_peak (S M : Finset (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ S)
    (p : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (D : ℝ)
    (hp : ∀ y ∈ S, p y ≤ p v) (hm : ∀ y ∈ M, p y = p v - D) :
    ∃ B : Finset (EuclideanSpace ℝ (Fin n)), ∃ q : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ y ∈ S, q y ≤ q v) ∧ (∀ y, y ∈ B ↔ y ∈ S ∧ q y = q v) ∧
      (∀ y ∈ M, q y = q v - D) ∧ dim (S : Set (EuclideanSpace ℝ (Fin n))) ≤ dim (B : Set (EuclideanSpace ℝ (Fin n))) + (dim (M : Set (EuclideanSpace ℝ (Fin n))) + 1) := by
  classical
  let C := S.powerset.filter fun B => ∃ q : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
    (∀ y ∈ S, q y ≤ q v) ∧ (∀ y, y ∈ B ↔ y ∈ S ∧ q y = q v) ∧
    (∀ y ∈ M, q y = q v - D)
  have hC : C.Nonempty := by
    refine ⟨S.filter (fun y => p y = p v), Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), p, hp, fun _ => Finset.mem_filter, hm⟩⟩
  obtain ⟨B,hB,hmax⟩ := C.exists_max_image Finset.card hC
  obtain ⟨-,q,hq,hb,hm'⟩ := Finset.mem_filter.mp hB
  refine ⟨B,q,hq,hb,hm',?_⟩
  have hvb := (hb v).mpr ⟨hv,rfl⟩
  let V := vectorSpan ℝ (B : Set (EuclideanSpace ℝ (Fin n)))
  let U := vectorSpan ℝ (insert v (M : Set (EuclideanSpace ℝ (Fin n))))
  let W := V ⊔ U
  suffices h : ∀ y ∈ S, y - v ∈ W by
    have hl : vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ≤ W := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (show v ∈ (S : Set (EuclideanSpace ℝ (Fin n))) from hv)]
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact h y hy
    have hu : Module.finrank ℝ U ≤ dim (M : Set (EuclideanSpace ℝ (Fin n))) + 1 :=
      finrank_vectorSpan_insert_le_set ℝ (M : Set (EuclideanSpace ℝ (Fin n))) v
    have hw : Module.finrank ℝ W + Module.finrank ℝ (V ⊓ U : Submodule ℝ _) =
        dim (B : Set (EuclideanSpace ℝ (Fin n))) + Module.finrank ℝ U := Submodule.finrank_sup_add_finrank_inf_eq V U
    exact (Submodule.finrank_mono hl).trans (by omega)
  intro z hz
  by_contra h
  obtain ⟨g, hg, hgz⟩ := positive_mod W (z - v) h
  have gB : ∀ y ∈ B, g y = g v := by
    intro y hy
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hg ((show V ≤ W from le_sup_left) (vsub_mem_vectorSpan ℝ hy hvb))
  have gM : ∀ y ∈ M, g y = g v := by
    intro y hy
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hg ((show U ≤ W from le_sup_right)
      (vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem v hy) (Set.mem_insert _ _)))
  rw [map_sub] at hgz
  obtain ⟨f,hf,he,⟨u,hu,hnu,heu⟩,a,-,ev⟩ :=
    pivot S B v q g 0 (by simpa using hq) (by simpa using hb) gB ⟨z,hz,sub_pos.mp hgz⟩
  simp only [add_zero] at hf he heu
  let T := S.filter (fun y => f y = f v)
  have hc : T ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      f, hf, fun _ => Finset.mem_filter, ?_⟩
    intro y hy
    rw [ev, ev, gM y hy, hm' y hy]
    ring
  exact (hmax T hc).not_gt (Finset.card_lt_card ⟨fun y hy =>
    Finset.mem_filter.mpr ⟨((hb y).mp hy).1, he y hy⟩,
      fun h => hnu (h (Finset.mem_filter.mpr ⟨hu,heu⟩))⟩)

-- Among the forms peaking strictly at v, maximize the number of ties on A.
-- Then expand the v-level with their gaps fixed. If the expanded face meets
-- A, the first new tie on A would contradict maximality.
private lemma visible (S A : Finset (EuclideanSpace ℝ (Fin n)))
    (hs : A ⊆ S) (ha : A.Nonempty) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ S) (hva : v ∉ A)
    (hp : ∃ g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), ∀ y ∈ S, y ≠ v → g y < g v) :
    ∃ (M B : Finset (EuclideanSpace ℝ (Fin n))) (g : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (b : ℝ),
      M.Nonempty ∧ (∀ y ∈ S, y ≠ v → g y < g v) ∧ (∀ y ∈ A, g y ≤ b) ∧
      (∀ y, y ∈ M ↔ y ∈ A ∧ g y = b) ∧ B.Nonempty ∧ B ⊆ S ∧ Disjoint A B ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin n)))) ∧
      dim (S : Set (EuclideanSpace ℝ (Fin n))) ≤ dim (B : Set (EuclideanSpace ℝ (Fin n))) + (dim (M : Set (EuclideanSpace ℝ (Fin n))) + 1) := by
  classical
  let C := A.powerset.filter fun M => ∃ (g : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (b : ℝ),
    M.Nonempty ∧ (∀ y ∈ S, y ≠ v → g y < g v) ∧ (∀ y ∈ A, g y ≤ b) ∧
      (∀ y, y ∈ M ↔ y ∈ A ∧ g y = b)
  have hC : C.Nonempty := by
    obtain ⟨g,hg⟩ := hp
    obtain ⟨x,hx,hm⟩ := A.exists_max_image g ha
    refine ⟨A.filter (fun y => g y = g x), Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),g,g x,
        ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩,hg,hm,fun _ => Finset.mem_filter⟩⟩
  obtain ⟨M,hM,hmax⟩ := C.exists_max_image Finset.card hC
  obtain ⟨-,g,b,hn,hg,hu,hm⟩ := Finset.mem_filter.mp hM
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hxa,hxg⟩ := (hm x).mp hx
  have lt : b < g v := hxg ▸ hg x (hs hxa) (fun e => hva (e ▸ hxa))
  obtain ⟨B,q,hq,hB,hqM,hd⟩ := expand_peak S M hv g (g v - b)
    (fun y hy => by
      by_cases h : y = v
      · exact (congrArg g h).le
      · exact (hg y hy h).le)
    (fun y hy => by rw [((hm y).mp hy).2]; ring)
  refine ⟨M,B,g,b,⟨x,hx⟩,hg,hu,hm,⟨v,(hB v).mpr ⟨hv,rfl⟩⟩,
    fun y hy => ((hB y).mp hy).1, ?_, exposed_slice S B q (q v) hq hB, hd⟩
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  have hz : q x < q z := by rw [hqM x hx, ((hB z).mp hzb).2]; linarith
  obtain ⟨f,hf,he,⟨u,hu',hnu,heu⟩,a,ha',ev⟩ :=
    pivot A M x g q 0 (by simpa [hxg] using hu) (by simpa [hxg] using hm)
      (fun y hy => (hqM y hy).trans (hqM x hx).symm) ⟨z,hza,hz⟩
  simp only [add_zero] at hf he heu
  let T := A.filter (fun y => f y = f x)
  have ht : T ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      f, f x, ⟨x,Finset.mem_filter.mpr ⟨hxa,rfl⟩⟩, ?_, hf, fun _ => Finset.mem_filter⟩
    intro y hy hne
    rw [ev,ev]
    exact add_lt_add_of_lt_of_le (hg y hy hne) (mul_le_mul_of_nonneg_left (hq y hy) ha')
  exact (hmax T ht).not_gt (Finset.card_lt_card ⟨fun y hy =>
    Finset.mem_filter.mpr ⟨((hm y).mp hy).1, he y hy⟩,
      fun h => hnu (h (Finset.mem_filter.mpr ⟨hu',heu⟩))⟩)

private lemma expose_cone (S A M : Finset (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ S)
    (h g : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (c b : ℝ)
    (hlt : h v < c)
    (ha : ∀ y, y ∈ A ↔ y ∈ S ∧ h y = c)
    (ho : ∀ y ∈ S, y ∉ A → h y ≤ h v)
    (hg : ∀ y ∈ S, y ≠ v → g y < g v)
    (hb : b < g v) (hu : ∀ y ∈ A, g y ≤ b)
    (hm : ∀ y, y ∈ M ↔ y ∈ A ∧ g y = b) :
    IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (convexHull ℝ (insert v (M : Set (EuclideanSpace ℝ (Fin n))))) := by
  classical
  let t := (g v - b) / (c - h v)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hlt.le)
  have eq : t * (c - h v) = g v - b := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  let q : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := g + t • h
  have ev (y) : q y = g y + t * h y := rfl
  have htie (y) (hy : y ∈ A) : q y = q v ↔ g y = b := by
    rw [ev, ev, ((ha y).mp hy).2]
    constructor <;> intro h' <;> linarith only [h',eq]
  have strict (y) (hy : y ∈ S) (hn : y ∉ A) (he : y ≠ v) : q y < q v := by
    rw [ev,ev]
    exact add_lt_add_of_lt_of_le (hg y hy he) (mul_le_mul_of_nonneg_left (ho y hy hn) ht)
  rw [← Finset.coe_insert]
  apply exposed_slice S _ q (q v)
  · intro y hy
    by_cases e : y = v
    · exact (congrArg q e).le
    by_cases hya : y ∈ A
    · rw [ev, ev, ((ha y).mp hya).2]
      linarith only [hu y hya,eq]
    · exact (strict y hy hya e).le
  · intro y
    rw [Finset.mem_insert, hm]
    by_cases e : y = v
    · simp [e,hv]
    by_cases hya : y ∈ A
    · simp [e,hya,((ha y).mp hya).1,htie y hya]
    · simp only [e, hya, false_and, or_self, false_iff, not_and]
      exact fun hy => (strict y hy hya e).ne

private lemma dim_above (T : Finset (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)}
    (h : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (hv : h v < c) (ht : ∀ y ∈ T, h y = c) (hn : T.Nonempty) :
    dim (T : Set (EuclideanSpace ℝ (Fin n))) < dim (insert v (T : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨x,hx⟩ := hn
  have ker : vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin n))) ≤ LinearMap.ker h.toLinearMap := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ (T : Set (EuclideanSpace ℝ (Fin n))) from hx)]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change h (y - x) = 0
    rw [map_sub,ht y hy,ht x hx,sub_self]
  by_contra! le
  have eq := Submodule.eq_of_le_of_finrank_le
    (vectorSpan_mono ℝ (Set.subset_insert v (T : Set (EuclideanSpace ℝ (Fin n))))) le
  rw [eq] at ker
  have e : h (x - v) = 0 := ker (vsub_mem_vectorSpan ℝ
    (Set.mem_insert_of_mem v hx) (Set.mem_insert _ _))
  rw [map_sub, ht x hx] at e
  exact (sub_pos.mpr hv).ne' e

private lemma cone_simplex (S M : Finset (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (h : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (hv : h v < c) (hm : ∀ y ∈ M, h y = c)
    (hp : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (convexHull ℝ (insert v (M : Set (EuclideanSpace ℝ (Fin n))))))
    (m : ℕ) (hm' : 1 ≤ m)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hn : F.Nonempty)
    (he : IsExposed ℝ (convexHull ℝ (M : Set (EuclideanSpace ℝ (Fin n)))) F)
    (hd : dim F = m) (hc : (Set.extremePoints ℝ F).ncard = m + 1) :
    ∃ G : Set (EuclideanSpace ℝ (Fin n)), G.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G ∧ dim G = m + 1 ∧
      (Set.extremePoints ℝ G).ncard = m + 1 + 1 := by
  classical
  obtain ⟨T,ht,et⟩ := face_vertices M hn he
  have hT : T ⊆ M := by
    intro y hy
    have hext : y ∈ Set.extremePoints ℝ F := by rw [← ht]; exact hy
    exact extremePoints_convexHull_subset (he.isExtreme.extremePoints_subset_extremePoints hext)
  have dt : dim (T : Set (EuclideanSpace ℝ (Fin n))) = m := by rw [← hull_dim, et, hd]
  have tn := pos_ne T (by omega)
  have inc := dim_above T h c hv (fun y hy => hm y (hT hy)) tn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨f,ef⟩ := he ⟨x,hx⟩
  have hm₀ : ∀ y ∈ M, f y ≤ f x := by
    rw [ef] at hx
    exact fun y hy => hx.2 y (subset_convexHull ℝ _ hy)
  let a := (f v - f x) / (c - h v)
  have ea : a * (c - h v) = f v - f x := div_mul_cancel₀ _ (sub_pos.mpr hv).ne'
  let g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := f + a • h
  have ev (y) : g y = f y + a * h y := rfl
  let U := insert v M
  let W := U.filter (fun y => g y = g v)
  have ub : ∀ y ∈ U, g y ≤ g v := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact le_rfl
    rw [ev,ev,hm y hy]
    linarith only [hm₀ y hy, ea]
  have eW := exposed_slice U W g (g v) ub (fun _ => Finset.mem_filter)
  have eq : convexHull ℝ (W : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (insert v (T : Set (EuclideanSpace ℝ (Fin n)))) := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro y hy
      obtain ⟨hu,eg⟩ := Finset.mem_filter.mp hy
      rcases Finset.mem_insert.mp hu with e | hy
      · exact subset_convexHull ℝ _ (Set.mem_insert_iff.mpr (Or.inl e))
      rw [ev, ev, hm y hy] at eg
      have e : f y = f x := by linarith only [eg, ea]
      apply convexHull_mono (Set.subset_insert _ _)
      rw [et, ef]
      rw [ef] at hx
      exact ⟨subset_convexHull ℝ _ hy, fun z hz => (hx.2 z hz).trans e.ge⟩
    · apply convexHull_mono
      intro y hy
      rcases Set.mem_insert_iff.mp hy with e | hy
      · subst y
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,rfl⟩
      have hy' : y ∈ F := by rw [← et]; exact subset_convexHull ℝ _ hy
      have hyM := hT hy
      rw [ef] at hy' hx
      have e := le_antisymm (hm₀ y hyM) (hy'.2 x hx.1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hyM, ?_⟩
      rw [ev, ev, hm y hyM]
      linarith only [e, ea]
  rw [eq, show (U : Set (EuclideanSpace ℝ (Fin n))) = insert v (M : Set (EuclideanSpace ℝ (Fin n))) by simp [U]] at eW
  rw [← Finset.coe_insert] at inc
  rw [← Finset.coe_insert, ← Finset.coe_insert] at eW
  rw [← ht, Set.ncard_coe_finset] at hc
  obtain ⟨G,hg,hge,dg,cg⟩ := sparse (m+1) (by omega) (insert v T) (by omega)
    (by have := Finset.card_insert_le v T; omega)
  exact ⟨G,hg,lift_exposed S hp (by
    rw [← Finset.coe_insert]
    exact lift_exposed (insert v M) eW hge),dg,cg⟩

-- For any proper face A, a shortage of dimension on the disjoint side
-- supplies enough dimension in the base of an exposed pyramid.
private lemma separated (m r : ℕ) (hm : 1 ≤ m)
    (S A : Finset (EuclideanSpace ℝ (Fin n)))
    (hs : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))
    (has : A ⊆ S) (an : A.Nonempty) (ca : A.card < S.card)
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (fu : ∀ y ∈ S, f y ≤ c) (ha : ∀ y, y ∈ A ↔ y ∈ S ∧ f y = c)
    (cover : ∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty →
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) R → r ≤ dim R →
      ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧ IsExposed ℝ R F ∧ dim F = m ∧
        (Set.extremePoints ℝ F).ncard = m + 1) :
    (∃ G : Set (EuclideanSpace ℝ (Fin n)), G.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G ∧
      dim G = m + 1 ∧ (Set.extremePoints ℝ G).ncard = m + 1 + 1) ∨
    ∃ B : Finset (EuclideanSpace ℝ (Fin n)), B.Nonempty ∧ B ⊆ S ∧ Disjoint A B ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) (convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin n)))) ∧
      dim (S : Set (EuclideanSpace ℝ (Fin n))) ≤ dim (B : Set (EuclideanSpace ℝ (Fin n))) + r := by
  classical
  have he := exposed_slice S A f c fu ha
  have out : (S \ A).Nonempty := by
    obtain ⟨x,hx,hxa⟩ := Finset.not_subset.mp (show ¬ S ⊆ A from
      fun h => ca.not_ge (Finset.card_le_card h))
    exact ⟨x,Finset.mem_sdiff.mpr ⟨hx,hxa⟩⟩
  obtain ⟨v,hv,ho⟩ := (S \ A).exists_max_image f out
  obtain ⟨hvs,hva⟩ := Finset.mem_sdiff.mp hv
  have hl : f v < c := (fu v hvs).lt_of_ne (fun e => hva ((ha v).mpr ⟨hvs,e⟩))
  obtain ⟨M,B,g,b,hmn,hg,gu,hM,hbn,hbs,dis,hbe,dimb⟩ :=
    visible S A has an hvs hva (sharp S v (hs hvs))
  by_cases big : r ≤ dim (M : Set (EuclideanSpace ℝ (Fin n)))
  · left
    have eM := exposed_slice A M g b gu hM
    have eP := lift_exposed S he eM
    obtain ⟨x,hx⟩ := hmn
    have hxa := ((hM x).mp hx).1
    have hb : b < g v := by
      rw [← ((hM x).mp hx).2]
      exact hg x (has hxa) (fun e => hva (e ▸ hxa))
    have eCone := expose_cone S A M hvs f g c b hl ha
      (fun y hy hy' => ho y (Finset.mem_sdiff.mpr ⟨hy,hy'⟩)) hg hb gu hM
    have nM : (convexHull ℝ (M : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
      ⟨x, subset_convexHull ℝ _ (show x ∈ (M : Set (EuclideanSpace ℝ (Fin n))) from hx)⟩
    obtain ⟨F,hnF,heF,dF,cF⟩ := cover _ nM eP (by rw [hull_dim]; exact big)
    exact cone_simplex S M f c hl
      (fun y hy => ((ha y).mp ((hM y).mp hy).1).2) eCone m hm hnF heF dF cF
  · exact Or.inr ⟨B,hbn,hbs,dis,hbe,by omega⟩

-- A rank r at which simplex m-faces are unavoidable forces vertex
-- doubling every r dimensions unless a simplex (m+1)-face appears.
private lemma doubling (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (t L : ℕ) (hl : t = 0 → L = 1) (p : ℕ) :
    ∀ (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
    S.Nonempty → (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ Set.extremePoints ℝ P →
    p * r + t ≤ dim (S : Set (EuclideanSpace ℝ (Fin n))) → S.card < 2 ^ p * L →
    (∀ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty → IsExposed ℝ P F → t ≤ dim F →
      L ≤ (Set.extremePoints ℝ F).ncard) →
    (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → r ≤ dim R →
      ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧ IsExposed ℝ R F ∧ dim F = m ∧
        (Set.extremePoints ℝ F).ncard = m + 1) →
    ∃ G : Set (EuclideanSpace ℝ (Fin n)), G.Nonempty ∧ IsExposed ℝ P G ∧
      dim G = m + 1 ∧ (Set.extremePoints ℝ G).ncard = m + 1 + 1 := by
  classical
  induction p with
  | zero =>
    intro S P hn _ hd hs low _
    obtain ⟨x,hx⟩ := hn
    have hne : P.Nonempty := ⟨x, subset_convexHull ℝ _ (show x ∈ (S : Set (EuclideanSpace ℝ (Fin n))) from hx)⟩
    have he : t ≤ dim P := by unfold P; rw [hull_dim]; omega
    have le := (low P hne (IsExposed.refl _) he).trans (Set.ncard_le_ncard
      extremePoints_convexHull_subset S.finite_toSet)
    rw [Set.ncard_coe_finset] at le
    rw [pow_zero,one_mul] at hs
    omega
  | succ p ih =>
    intro S P hn hs hd hc low cover
    rw [Nat.succ_mul] at hd
    rw [pow_succ, mul_right_comm] at hc
    have recur (T : Finset (EuclideanSpace ℝ (Fin n))) (ht : T.Nonempty)
        (sub : T ⊆ S) (he : IsExposed ℝ P (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))))
        (dt : p * r + t ≤ dim (T : Set (EuclideanSpace ℝ (Fin n)))) (ct : T.card < 2 ^ p * L) :
        ∃ G : Set (EuclideanSpace ℝ (Fin n)), G.Nonempty ∧ IsExposed ℝ P G ∧
          dim G = m + 1 ∧ (Set.extremePoints ℝ G).ncard = m + 1 + 1 := by
      have extT : (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ Set.extremePoints ℝ (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) := by
        rw [he.isExtreme.extremePoints_eq]
        exact fun y hy => ⟨subset_convexHull ℝ _ hy, hs (sub hy)⟩
      obtain ⟨G,hg,hg',d,c⟩ := ih T ht extT dt ct
        (fun F hf eF => low F hf (lift_exposed S he eF))
        (fun R hR eR => cover R hR (lift_exposed S he eR))
      exact ⟨G,hg,lift_exposed S he hg',d,c⟩
    have hdim : 1 < dim (S : Set (EuclideanSpace ℝ (Fin n))) := by
      by_cases h : p = 0
      · subst p
        obtain ⟨D,hD,-,cd⟩ := dense_basis S hn
        have := Finset.card_le_card hD
        by_cases tz : t = 0
        · rw [pow_zero, hl tz, one_mul] at hc
          omega
        · omega
      · have := Nat.mul_pos (Nat.pos_of_ne_zero h) hr
        omega
    obtain ⟨A,has,he,da,ca,-,f,c,fu,ha⟩ := drop S (by omega)
    have an := pos_ne A (by omega)
    by_cases small : A.card < 2 ^ p * L
    · exact recur A an has he (by omega) small
    rcases separated m r hm S A hs has an ca f c fu ha cover with
      conclusion | ⟨B,hbn,hbs,dis,hbe,dimb⟩
    · exact conclusion
    · have cards := Finset.card_le_card (Finset.union_subset has hbs)
      rw [Finset.card_union_of_disjoint dis] at cards
      exact recur B hbn hbs hbe (by omega) (by omega)

private lemma vertex_pos (S : Finset (EuclideanSpace ℝ (Fin n)))
    (F : Set (EuclideanSpace ℝ (Fin n))) (hne : F.Nonempty)
    (he : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F) :
    1 ≤ (Set.extremePoints ℝ F).ncard := by
  obtain ⟨T, ht, et⟩ := face_vertices S hne he
  rw [← ht,Set.ncard_coe_finset]
  apply Finset.card_pos.mpr
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.coe_empty,convexHull_empty] at et
  exact hne.ne_empty et.symm

-- Unconditional consequence for all dimensions. Taking k = 1 gives the
-- 2^p bound without triangles. Taking k = 2 forces tetrahedra for
-- polytopes of dimension at least p^2 with fewer than 2^p vertices.
lemma few_vertices_simplex (p : ℕ) (hp : 1 ≤ p) (k : ℕ)
    (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hd : p ^ k ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))
    (hv : (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))).ncard < 2 ^ p) :
    ∃ G : Set (EuclideanSpace ℝ (Fin n)), G.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G ∧ dim G = k + 1 ∧
      (Set.extremePoints ℝ G).ncard = k + 1 + 1 := by
  induction k generalizing S with
  | zero =>
    rw [pow_zero, hull_dim] at hd
    obtain ⟨F,hf,ef,df,vf⟩ := edge S hd
    exact sparse_face S hf ef 1 (by omega) (by omega) (by omega)
  | succ k ih =>
    obtain ⟨T,-,ht,et⟩ := vertices S
    have pk : 1 ≤ p ^ k := by exact Nat.pow_pos hp
    rw [← et, hull_dim, pow_succ'] at hd
    have hn := pos_ne T (lt_of_lt_of_le (Nat.mul_pos hp pk) hd)
    have sub : (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ Set.extremePoints ℝ (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) := by
      rw [et,ht]
    rw [← ht, Set.ncard_coe_finset] at hv
    have h := doubling (k+1) (p^k) (by omega) pk 0 1 (fun _ => rfl) p T hn sub
      (by simpa using hd) (by simpa using hv)
      (fun F hf ef _ => vertex_pos T F hf ef)
    rw [et] at h
    apply h
    intro R hr er dr
    obtain ⟨U,-,eu⟩ := face_vertices S hr er
    have h' := ih U
    rw [eu] at h'
    refine h' dr ?_
    have hsub : Set.extremePoints ℝ R ⊆ (T : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [ht]
      exact er.isExtreme.extremePoints_subset_extremePoints
    have le := Set.ncard_le_ncard hsub T.finite_toSet
    rw [Set.ncard_coe_finset] at le
    exact le.trans_lt hv

private lemma has_edge (S : Finset (EuclideanSpace ℝ (Fin n)))
    (R : Set (EuclideanSpace ℝ (Fin n))) (hr : R.Nonempty)
    (he : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) R) (dr : 1 ≤ dim R) :
    ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧ IsExposed ℝ R F ∧ dim F = 1 ∧
      (Set.extremePoints ℝ F).ncard = 1 + 1 := by
  obtain ⟨U,-,eu⟩ := face_vertices S hr he
  have du : 1 ≤ dim (U : Set (EuclideanSpace ℝ (Fin n))) := by rw [← hull_dim, eu]; exact dr
  obtain ⟨F,hf,eF,dF,cF⟩ := edge U du
  have dl : 2 ≤ (Set.extremePoints ℝ F).ncard := by
    obtain ⟨W,hw,ew⟩ := face_vertices U hf eF
    have dw : dim (W : Set (EuclideanSpace ℝ (Fin n))) = 1 := by rw [← hull_dim, ew, dF]
    obtain ⟨D,hD,-,cd⟩ := dense_basis W (pos_ne W (by omega))
    have := Finset.card_le_card hD
    rw [← hw,Set.ncard_coe_finset]
    omega
  rw [eu] at eF
  exact ⟨F,hf,eF,dF,le_antisymm cF dl⟩

-- The case m = r = 1. Every nondegenerate face contains an edge.
private lemma triangle_growth (S : Finset (EuclideanSpace ℝ (Fin n)))
    (t L p : ℕ) (hl : t = 0 → L = 1)
    (hn : (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hd : p + t ≤ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))
    (nt : ∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty →
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) A → dim A = 2 →
      (Set.extremePoints ℝ A).ncard ≠ 3)
    (low : ∀ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty →
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F → t ≤ dim F →
      L ≤ (Set.extremePoints ℝ F).ncard) :
    2 ^ p * L ≤ (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))).ncard := by
  by_contra! h
  obtain ⟨T,-,ht,et⟩ := vertices S
  have hT : T.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.coe_empty, convexHull_empty] at et
    exact hn.ne_empty et.symm
  have sub : (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ Set.extremePoints ℝ (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [et,ht]
  rw [← ht, Set.ncard_coe_finset] at h
  have ht' : p * 1 + t ≤ dim (T : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [mul_one, ← hull_dim, et]
    exact hd
  have hu := doubling 1 1 le_rfl le_rfl t L hl p T hT sub ht' h
  rw [et] at hu
  obtain ⟨G,hg,he,dg,cg⟩ := hu low (has_edge S)
  exact nt G hg he dg cg

private lemma triangle_floor (S : Finset (EuclideanSpace ℝ (Fin n)))
    (F : Set (EuclideanSpace ℝ (Fin n))) (hn : F.Nonempty)
    (he : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F)
    (nt : ∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty →
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) A → dim A = 2 →
      (Set.extremePoints ℝ A).ncard ≠ 3) :
    2 ^ dim F ≤ (Set.extremePoints ℝ F).ncard := by
  obtain ⟨T,-,eq⟩ := face_vertices S hn he
  have h := triangle_growth T 0 1 (dim F) (fun _ => rfl)
  rw [eq, Nat.add_zero, mul_one] at h
  exact h hn le_rfl (fun A ha ea => nt A ha (lift_exposed S he ea))
    (fun A ha ea _ => vertex_pos S A ha (lift_exposed S he ea))

-- Excess at a fixed rank would double at every larger rank.
private lemma descend_small (S : Finset (EuclideanSpace ℝ (Fin n)))
    (nt : ∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty →
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) A → dim A = 2 →
      (Set.extremePoints ℝ A).ncard ≠ 3)
    (k p : ℕ) (hk : 0 < k)
    {G : Set (EuclideanSpace ℝ (Fin n))} (hn : G.Nonempty)
    (he : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G) (hd : p + k ≤ dim G)
    (hv : (Set.extremePoints ℝ G).ncard < 2 ^ p * (2 ^ k + 1)) :
    ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F ∧ dim F = k ∧
      (Set.extremePoints ℝ F).ncard ≤ 2 ^ k := by
  classical
  by_contra bad
  obtain ⟨T,-,et⟩ := face_vertices S hn he
  have h := triangle_growth T k (2 ^ k + 1) p (by omega)
  rw [et] at h
  apply hv.not_ge
  refine h hn hd (fun A ha ea => nt A ha (lift_exposed S he ea)) ?_
  intro F hf ef df
  have e := lift_exposed S he ef
  rcases df.eq_or_lt with d | d
  · exact Nat.succ_le_of_lt (lt_of_not_ge (fun le => bad ⟨F,hf,e,d.symm,le⟩))
  · exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_right (by decide : 1 < 2) d).trans_le
      (triangle_floor S F hf e nt))

-- At equality a facet must account for exactly half the vertices.
-- All remaining vertices form one exposed facet.
lemma opposite (S : Finset (EuclideanSpace ℝ (Fin n)))
    (nt : ∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty →
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) A → dim A = 2 →
      (Set.extremePoints ℝ A).ncard ≠ 3)
    (hv : (Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))).ncard =
      2 ^ dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))
    (F : Set (EuclideanSpace ℝ (Fin n))) (hn : F.Nonempty)
    (he : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F)
    (hd : dim F + 1 = dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))) :
    (Set.extremePoints ℝ F).ncard = 2 ^ dim F ∧
    ∃ G : Set (EuclideanSpace ℝ (Fin n)), G.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) G ∧ dim G = dim F ∧
      Set.extremePoints ℝ G = Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) \ F := by
  classical
  let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  obtain ⟨U,-,hu,eu⟩ := vertices S
  obtain ⟨A,ha,ea⟩ := face_vertices S hn he
  have hA : (A : Set (EuclideanSpace ℝ (Fin n))) = F ∩ (U : Set (EuclideanSpace ℝ (Fin n))) := by rw [ha, hu, he.isExtreme.extremePoints_eq]
  have sub : A ⊆ U := fun y hy => (show y ∈ F ∩ (U : Set (EuclideanSpace ℝ (Fin n))) by rw [← hA]; exact hy).2
  have lt : A.card < U.card := by
    apply Finset.card_lt_card
    refine ⟨sub,fun h => ?_⟩
    have e : F = P := by rw [← ea, Finset.Subset.antisymm sub h,eu]
    change dim F + 1 = dim P at hd
    rw [e] at hd
    omega
  have an : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.coe_empty,convexHull_empty] at ea
    exact hn.ne_empty ea.symm
  obtain ⟨x,hx⟩ := hn
  have hxp := he.subset hx
  obtain ⟨f,ef⟩ := he ⟨x,hx⟩
  have ub : ∀ y ∈ P, f y ≤ f x := by rw [ef] at hx; exact hx.2
  have hup : ∀ y ∈ U, y ∈ P := fun y hy =>
    (show y ∈ Set.extremePoints ℝ P by unfold P; rw [← hu]; exact hy).1
  have cut : ∀ y, y ∈ A ↔ y ∈ U ∧ f y = f x := by
    intro y
    change y ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ↔ _
    rw [hA,ef]
    constructor
    · rintro ⟨⟨hy,h⟩,hyu⟩
      exact ⟨hyu, le_antisymm (ub y hy) (h x hxp)⟩
    · rintro ⟨hy,e⟩
      exact ⟨⟨hup y hy,fun z hz => (ub z hz).trans e.ge⟩,hy⟩
  have subU : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Set.extremePoints ℝ (convexHull ℝ (U : Set (EuclideanSpace ℝ (Fin n)))) := by rw [eu,hu]
  rcases separated 1 1 le_rfl U A subU sub an lt f (f x)
      (fun y hy => ub y (hup y hy)) cut (has_edge U) with
    ⟨G,hg,eG,dG,cG⟩ | ⟨B,hB,hbu,hdis,eb,db⟩
  · rw [eu] at eG
    exact (nt G hg eG dG cG).elim
  rw [eu] at eb
  let G := convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin n)))
  have hnG : G.Nonempty := by
    obtain ⟨y,hy⟩ := hB
    exact ⟨y,subset_convexHull ℝ _ (show y ∈ (B : Set (EuclideanSpace ℝ (Fin n))) from hy)⟩
  have vB : Set.extremePoints ℝ G = (B : Set (EuclideanSpace ℝ (Fin n))) := by
    apply Set.Subset.antisymm extremePoints_convexHull_subset
    rw [show Set.extremePoints ℝ G = G ∩ Set.extremePoints ℝ P from eb.isExtreme.extremePoints_eq]
    rw [show Set.extremePoints ℝ P = (U : Set (EuclideanSpace ℝ (Fin n))) from hu.symm]
    exact fun y hy => ⟨subset_convexHull ℝ _ hy,hbu hy⟩
  have dl : dim F ≤ dim G := by
    rw [← hull_dim (U : Set (EuclideanSpace ℝ (Fin n))), eu, ← hull_dim (B : Set (EuclideanSpace ℝ (Fin n)))] at db
    exact Nat.le_of_succ_le_succ (hd.le.trans db)
  have fa := triangle_floor S F ⟨x,hx⟩ he nt
  have gb : 2 ^ dim G ≤ (Set.extremePoints ℝ G).ncard := triangle_floor S G hnG eb nt
  rw [← ha,Set.ncard_coe_finset] at fa
  rw [vB,Set.ncard_coe_finset] at gb
  rw [← hu,Set.ncard_coe_finset,← hd,pow_succ] at hv
  have lower : 2 ^ dim F ≤ B.card := (Nat.pow_le_pow_right (by decide : 0 < 2) dl).trans gb
  have incl := Finset.union_subset sub hbu
  have cards := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint hdis] at cards
  have dg : dim G = dim F := by
    by_contra e
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (dl.lt_of_ne (Ne.symm e))
    omega
  refine ⟨by rw [← ha,Set.ncard_coe_finset]; omega, G,hnG,eb,dg,?_⟩
  have un := Finset.eq_of_subset_of_card_le incl
    (by rw [Finset.card_union_of_disjoint hdis]; omega)
  rw [vB, ← hu]
  ext y
  constructor
  · intro hy
    refine ⟨hbu hy,fun hf => ?_⟩
    have hAy : y ∈ A := by
      change y ∈ (A : Set (EuclideanSpace ℝ (Fin n)))
      rw [hA]
      exact ⟨hf,hbu hy⟩
    exact Finset.disjoint_left.mp hdis hAy hy
  · rintro ⟨hy,hf⟩
    have hy' : y ∈ A ∪ B := un.symm ▸ (show y ∈ U from hy)
    exact (Finset.mem_union.mp hy').resolve_left (fun ha' =>
      hf (show y ∈ F ∩ (U : Set (EuclideanSpace ℝ (Fin n))) by rw [← hA]; exact ha').1)

-- The growth question. No simplex above dimension two occurs in its statement.
-- If triangles occur in every r-face, seek a face with fewer than
-- 2^p vertices at dimension at least p*r.
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ d : ℕ,
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
    d ≤ dim P →
    (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = r →
      ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty ∧ IsExposed ℝ R A ∧ dim A = 2 ∧
        (Set.extremePoints ℝ A).ncard = 3) →
    ∃ (F : Set (EuclideanSpace ℝ (Fin n))) (p : ℕ), F.Nonempty ∧ IsExposed ℝ P F ∧
      p * r ≤ dim F ∧ (Set.extremePoints ℝ F).ncard < 2 ^ p

-- The numerical question for two consecutive dimensions without triangular faces.
def H2 : Prop :=
  ∀ m r : ℕ, 1 ≤ m → m ≤ r → ∃ d : ℕ,
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
    d ≤ dim P →
    (∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty → IsExposed ℝ P A → dim A = 2 →
      (Set.extremePoints ℝ A).ncard ≠ 3) →
    (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = r →
      ∃ M : Set (EuclideanSpace ℝ (Fin n)), M.Nonempty ∧ IsExposed ℝ R M ∧ dim M = m ∧
        (Set.extremePoints ℝ M).ncard ≤ 2 ^ m) →
    ∃ (G : Set (EuclideanSpace ℝ (Fin n))) (p : ℕ), G.Nonempty ∧ IsExposed ℝ P G ∧
      p + (m + 1) ≤ dim G ∧ (Set.extremePoints ℝ G).ncard < 2 ^ p * (2 ^ (m + 1) + 1)

-- Restricted equality case of Blind and Blind (1990), Convex polytopes
-- without triangular faces. The opposite facet data are given here.
def H3 : Prop :=
  ∀ (k n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
    1 ≤ k → dim P = k →
    (∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty → IsExposed ℝ P A → dim A = 2 →
      (Set.extremePoints ℝ A).ncard ≠ 3) →
    (Set.extremePoints ℝ P).ncard = 2 ^ k →
    (∀ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty → IsExposed ℝ P F → dim F + 1 = dim P →
      (Set.extremePoints ℝ F).ncard = 2 ^ dim F ∧
      ∃ G : Set (EuclideanSpace ℝ (Fin n)), G.Nonempty ∧ IsExposed ℝ P G ∧ dim G = dim F ∧
        Set.extremePoints ℝ G = Set.extremePoints ℝ P \ F) →
    Nonempty (Faces P ≃o Faces (cube k))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_cube_simplex_conjecture.main := by
  classical
  have small_face (up : H2) (k : ℕ) (hk : 1 ≤ k) :
      ∃ d : ℕ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
      let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
      d ≤ dim P →
      (∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty → IsExposed ℝ P A → dim A = 2 →
        (Set.extremePoints ℝ A).ncard ≠ 3) →
      ∃ G : Set (EuclideanSpace ℝ (Fin n)), G.Nonempty ∧ IsExposed ℝ P G ∧ dim G = k ∧
        (Set.extremePoints ℝ G).ncard ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨1, ?_⟩
      intro n S P hd _
      have h : 1 ≤ dim (S : Set (EuclideanSpace ℝ (Fin n))) := hd.trans (hull_dim _).le
      simpa [P] using edge S h
    | succ m hm ih =>
      obtain ⟨r,hr⟩ := ih
      obtain ⟨d,hd⟩ := up m (max m r) hm (le_max_left _ _)
      refine ⟨max d (max m r), ?_⟩
      intro n S P hP ht
      have hu : ∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R →
          dim R = max m r →
          ∃ M : Set (EuclideanSpace ℝ (Fin n)), M.Nonempty ∧ IsExposed ℝ R M ∧
            dim M = m ∧ (Set.extremePoints ℝ M).ncard ≤ 2 ^ m := by
        intro R hn he hdR
        obtain ⟨T, -, eq⟩ := face_vertices S hn he
        have h := hr n T
        rw [eq] at h
        exact h ((le_max_right m r).trans hdR.ge)
          (fun A hA hE => ht A hA (lift_exposed S he hE))
      obtain ⟨G,p,hn,he,dd,lv⟩ := hd n S ((le_max_left _ _).trans hP) ht hu
      exact descend_small S ht (m+1) p (by omega) hn he dd lv

  have amplify (up : H1) (d j : ℕ) (hj : 2 ≤ j) :
      ∃ b : ℕ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
        let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
        b ≤ dim P →
        (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → d ≤ dim R →
          ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty ∧ IsExposed ℝ R A ∧ dim A = 2 ∧
            (Set.extremePoints ℝ A).ncard = 3) →
        ∃ F : Set (EuclideanSpace ℝ (Fin n)), F.Nonempty ∧ IsExposed ℝ P F ∧ dim F = j ∧
          (Set.extremePoints ℝ F).ncard = j + 1 := by
    induction j, hj using Nat.le_induction with
    | base =>
      refine ⟨max 1 d, ?_⟩
      intro n S P hd ht
      have hs : 0 < dim (S : Set (EuclideanSpace ℝ (Fin n))) :=
        lt_of_lt_of_le (by omega : 0 < max 1 d) (hd.trans (hull_dim _).le)
      obtain ⟨x,hx⟩ := pos_ne S hs
      have hn : P.Nonempty := ⟨x,subset_convexHull ℝ _ (show x ∈ (S : Set (EuclideanSpace ℝ (Fin n))) from hx)⟩
      exact ht P hn (IsExposed.refl _) ((le_max_right _ _).trans hd)
    | succ m hm ih =>
      obtain ⟨r, hr⟩ := ih
      let t := max 2 (max d r)
      have t2 : 2 ≤ t := le_max_left _ _
      have td : d ≤ t := (le_max_left _ _).trans (le_max_right _ _)
      have tr : r ≤ t := (le_max_right _ _).trans (le_max_right _ _)
      obtain ⟨D, hD⟩ := up t t2
      refine ⟨max D t, ?_⟩
      intro n S P hd ht
      obtain ⟨G,p,hn,he,hg,hv⟩ := hD n S ((le_max_left _ _).trans hd)
        (fun R hR eR dr => ht R hR eR (td.trans dr.ge))
      obtain ⟨T, vt, et⟩ := face_vertices S hn he
      have hnT : T.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty, convexHull_empty] at et
        exact hn.ne_empty et.symm
      have hsub : (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ Set.extremePoints ℝ (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) := by
        rw [et,vt]
      rw [← vt,Set.ncard_coe_finset] at hv
      have dt : p * t ≤ dim (T : Set (EuclideanSpace ℝ (Fin n))) := by rw [← hull_dim, et]; exact hg
      have hu := doubling m t (by omega) (by omega) 0 1 (fun _ => rfl) p T hnT hsub
        (by simpa using dt) (by simpa using hv)
        (fun F hnF heF _ => vertex_pos T F hnF heF)
      rw [et] at hu
      have allM : ∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ G R →
          t ≤ dim R →
          ∃ M : Set (EuclideanSpace ℝ (Fin n)), M.Nonempty ∧ IsExposed ℝ R M ∧
            dim M = m ∧ (Set.extremePoints ℝ M).ncard = m + 1 := by
        intro R hR er dr
        have eP := lift_exposed S he er
        obtain ⟨U, -, eu⟩ := face_vertices S hR eP
        have h := hr n U
        rw [eu] at h
        exact h (tr.trans dr) (fun A hA hE => ht A hA (lift_exposed S eP hE))
      obtain ⟨F, fne, fe, fd, fv⟩ := hu allM
      exact ⟨F, fne, lift_exposed S he fe, fd, fv⟩
  intro up nextCube rigid k hk
  obtain ⟨r, hr⟩ := small_face nextCube k hk
  obtain ⟨d, hd⟩ := amplify up r (max 2 k) (le_max_left _ _)
  refine ⟨d, ?_⟩
  intro n S hS
  let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  by_cases ht : ∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → r ≤ dim R →
        ∃ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty ∧ IsExposed ℝ R A ∧ dim A = 2 ∧
          (Set.extremePoints ℝ A).ncard = 3
  · obtain ⟨F, hn, he, h, v⟩ := hd n S hS ht
    obtain ⟨G, hn', he', h', v'⟩ :=
      sparse_face S hn he k hk (by omega) (by omega)
    exact ⟨G,hn',he',h',Or.inl v'⟩
  · push Not at ht
    obtain ⟨R,hn,he,hdR,ht⟩ := ht
    obtain ⟨T,-,eq⟩ := face_vertices S hn he
    have h := hr n T
    rw [eq] at h
    obtain ⟨G,hG,hg,dimG,vG⟩ := h hdR ht
    have hGP := lift_exposed S he hg
    obtain ⟨U,-,eu⟩ := face_vertices S hG hGP
    rw [← eq] at hg ht
    have low := triangle_floor T G hG hg ht
    rw [dimG] at low
    have ntG : ∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty → IsExposed ℝ G A →
        dim A = 2 → (Set.extremePoints ℝ A).ncard ≠ 3 :=
      fun A hA hE => ht A hA (lift_exposed T hg hE)
    have size := le_antisymm vG low
    have op := opposite U
    have hc := rigid k n U
    rw [eu] at hc op
    exact ⟨G,hG,hGP,dimG,Or.inr (hc hk dimG ntG size (op ntG (by rw [dimG, size])))⟩

end OMA.R_opg_cube_simplex_conjecture_R3
