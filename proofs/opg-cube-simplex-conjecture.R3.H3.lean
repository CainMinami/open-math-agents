import OMAReductions.R_opg_cube_simplex_conjecture_R3
-- Credit: @Zac0dev

open OMA.S_opg_cube_simplex_conjecture
open OMA.R_opg_cube_simplex_conjecture_R3

namespace CubeRecognition

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/- The finite supporting-plane arguments below are adapted from the private
lemmas of R3. In saturation we retain a prescribed face and a positive
gap at a prescribed point. -/

private lemma hull_dim (S : Set (E n)) :
    dim (convexHull ℝ S) = dim S := by
  unfold dim
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

private lemma exposed_slice (S T : Finset (E n))
    (f : StrongDual ℝ (E n)) (c : ℝ)
    (hub : ∀ y ∈ S, f y ≤ c) (ht : ∀ y, y ∈ T ↔ y ∈ S ∧ f y = c) :
    IsExposed ℝ (convexHull ℝ (S : Set (E n))) (convexHull ℝ (T : Set (E n))) := by
  classical
  have sub : (T : Set (E n)) ⊆ (S : Set (E n)) := fun y hy => ((ht y).mp hy).1
  have upper : convexHull ℝ (S : Set (E n)) ⊆ {y | f y ≤ c} :=
    convexHull_min (fun y hy => hub y hy) (convex_halfSpace_le f.toLinearMap.isLinear c)
  have eq : convexHull ℝ (T : Set (E n)) ⊆ {y | f y = c} :=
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

private lemma pivot (S T : Finset (E n)) (x : E n)
    (f g : StrongDual ℝ (E n))
    (D : ℝ)
    (hf : ∀ y ∈ S, f y ≤ f x + D)
    (ht : ∀ y, y ∈ T ↔ y ∈ S ∧ f y = f x + D)
    (hg : ∀ y ∈ T, g y = g x) (hz : ∃ z ∈ S, g x < g z) :
    ∃ f' : StrongDual ℝ (E n),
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
  let f' : StrongDual ℝ (E n) := f + q u • g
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

private lemma positive_mod (W : Submodule ℝ (E n))
    (w : E n) (h : w ∉ W) :
    ∃ g : StrongDual ℝ (E n), W ≤ g.toLinearMap.ker ∧ 0 < g w := by
  obtain ⟨g₀,hz₀,hg₀⟩ := Submodule.exists_le_ker_of_notMem h
  rcases hz₀.lt_or_gt with hneg|hpos
  · refine ⟨(-g₀).toContinuousLinearMap, ?_, neg_pos.mpr hneg⟩
    intro v hv
    change -g₀ v = 0
    rw [show g₀ v = 0 from hg₀ hv, neg_zero]
  · exact ⟨g₀.toContinuousLinearMap,hg₀,hpos⟩

private lemma saturated (S : Finset (E n)) (x : E n)
    (D : ℝ) (A : Set (E n)) (f₀ : StrongDual ℝ (E n))
    (h₀ : ∀ y ∈ S, f₀ y ≤ f₀ x + D)
    (a₀ : ∀ y ∈ A, y ∈ S ∧ f₀ y = f₀ x + D) :
    ∃ T : Finset (E n), ∃ f : StrongDual ℝ (E n),
      (∀ y ∈ S, f y ≤ f x + D) ∧ (∀ y, y ∈ T ↔ y ∈ S ∧ f y = f x + D) ∧
      A ⊆ (T : Set (E n)) ∧
      vectorSpan ℝ (S : Set (E n)) ≤ vectorSpan ℝ (insert x (T : Set (E n))) := by
  classical
  let C := S.powerset.filter fun (T : Finset (E n)) => ∃ f : StrongDual ℝ (E n),
    (∀ y ∈ S, f y ≤ f x + D) ∧ (∀ y, y ∈ T ↔ y ∈ S ∧ f y = f x + D)
    ∧ A ⊆ (T : Set (E n))
  have hC : C.Nonempty := by
    refine ⟨S.filter (fun y => f₀ y = f₀ x + D), Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), f₀, h₀,
        fun _ => Finset.mem_filter, fun y hy => Finset.mem_filter.mpr (a₀ y hy)⟩⟩
  obtain ⟨T,ht,hmax⟩ := C.exists_max_image Finset.card hC
  obtain ⟨-,f,hf,hT,ha⟩ := Finset.mem_filter.mp ht
  refine ⟨T,f,hf,hT,ha,?_⟩
  let W := vectorSpan ℝ (insert x (T : Set (E n)))
  suffices h : ∀ y ∈ S, y - x ∈ W by
    by_cases hn : S.Nonempty
    · obtain ⟨a,ha⟩ := hn
      rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ (S : Set (E n)) from ha)]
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
  obtain ⟨f', hf', hT', ⟨u, hu, hut, hu'⟩, -⟩ := pivot S T x f g D hf hT gT ⟨z,hz,gz⟩
  let U := S.filter (fun y => f' y = f' x + D)
  have Uc : U ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), f', hf', fun _ => Finset.mem_filter,
      fun y hy => Finset.mem_filter.mpr ⟨((hT y).mp (ha hy)).1, hT' y (ha hy)⟩⟩
  apply (hmax U Uc).not_gt
  exact Finset.card_lt_card ⟨fun y hy => Finset.mem_filter.mpr ⟨((hT y).mp hy).1, hT' y hy⟩,
    fun h => hut (h (Finset.mem_filter.mpr ⟨hu,hu'⟩))⟩

-- Face transitivity from reductions/opg-cube-simplex-conjecture.R2.lean, credit @TheBeems.
private lemma lift_exposed {n : ℕ} (S : Finset (E n))
    {F G : Set (E n)}
    (hf : IsExposed ℝ (convexHull ℝ (S : Set (E n))) F)
    (hg : IsExposed ℝ F G) :
    IsExposed ℝ (convexHull ℝ (S : Set (E n))) G := by
  classical
  intro hne
  obtain ⟨x, hx⟩ := hne
  let P := convexHull ℝ (S : Set (E n))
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
  let l : StrongDual ℝ (E n) := c • f + g
  have leval (y) : l y = c * f y + g y := rfl
  have upper : ∀ y ∈ P, l y ≤ l x := by
    have cv : Convex ℝ {y | l y ≤ l x} :=
      convex_halfSpace_le l.toLinearMap.isLinear (l x)
    have sub : (S : Set (E n)) ⊆ {y | l y ≤ l x} := by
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

private lemma sharp (S : Finset (E n)) (x : E n)
    (hx : x ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set (E n)))) :
    ∃ g : StrongDual ℝ (E n), ∀ y ∈ S, y ≠ x → g y < g x := by
  classical
  let T := S.erase x
  have hn : x ∉ convexHull ℝ (T : Set (E n)) := by
    intro h
    have sub : (S : Set (E n)) ⊆ convexHull ℝ (T : Set (E n)) := by
      intro y hy
      by_cases e : y = x
      · rwa [e]
      exact subset_convexHull ℝ _ (show y ∈ (T : Set (E n)) from Finset.mem_erase.mpr ⟨e,hy⟩)
    have eq : convexHull ℝ (S : Set (E n)) = convexHull ℝ (T : Set (E n)) :=
      Set.Subset.antisymm (convexHull_min sub (convex_convexHull ℝ _))
        (convexHull_mono (show (T : Set (E n)) ⊆ (S : Set (E n)) from Finset.erase_subset _ _))
    rw [eq] at hx
    exact (Finset.notMem_erase x S) (extremePoints_convexHull_subset hx)
  obtain ⟨g,c,hc,hg⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (T.finite_toSet.isCompact_convexHull ℝ).isClosed hn
  exact ⟨g,fun y hy he => (hc y (subset_convexHull ℝ _ (show y ∈ (T : Set (E n)) from
    Finset.mem_erase.mpr ⟨he,hy⟩))).trans hg⟩

abbrev V (P : Set (E n)) := Set.extremePoints ℝ P

def Poly (P : Set (E n)) : Prop :=
  ∃ S : Finset (E n), convexHull ℝ (S : Set (E n)) = P

structure Facet (P F : Set (E n)) : Prop where
  ne : F.Nonempty
  exp : IsExposed ℝ P F
  rank : dim F + 1 = dim P

variable {P F A B : Set (E n)} {x z : E n}

lemma Poly.fin (p : Poly P) : (V P).Finite := by
  obtain ⟨S,rfl⟩ := p
  exact S.finite_toSet.subset extremePoints_convexHull_subset

lemma Poly.hull (p : Poly P) (h : IsExposed ℝ P A) : convexHull ℝ (V A) = A := by
  have hf := p.fin.subset h.isExtreme.extremePoints_subset_extremePoints
  obtain ⟨S,rfl⟩ := p
  rw [← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints (h.isCompact (S.finite_toSet.isCompact_convexHull ℝ))
    (h.convex (convex_convexHull ℝ _))

lemma Poly.face (p : Poly P) (h : IsExposed ℝ P A) : Poly A := by
  classical
  have hf := p.fin.subset h.isExtreme.extremePoints_subset_extremePoints
  exact ⟨hf.toFinset, by rw [hf.coe_toFinset]; exact p.hull h⟩

lemma Poly.lift (p : Poly P) (h : IsExposed ℝ P A) (g : IsExposed ℝ A B) :
    IsExposed ℝ P B := by
  obtain ⟨S,rfl⟩ := p
  exact lift_exposed S h g

lemma Poly.vertex (p : Poly P) (hx : x ∈ V P) : IsExposed ℝ P {x} := by
  classical
  obtain ⟨S,rfl⟩ := p
  obtain ⟨f,hf⟩ := sharp S x hx
  have h := exposed_slice S {x} f (f x) (fun y hy => by
    by_cases e : y = x
    · exact (congrArg f e).le
    exact (hf y hy e).le) (by
      intro y
      rw [Finset.mem_singleton]
      exact ⟨fun e => e.symm ▸ And.intro (extremePoints_convexHull_subset hx) rfl,
        fun ⟨hy,e⟩ => by_contra fun ne => (hf y hy ne).ne e⟩)
  simpa using h

lemma Poly.vne (p : Poly P) (hn : P.Nonempty) : (V P).Nonempty := by
  by_contra h
  have e := p.hull (IsExposed.refl P)
  rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at e
  exact hn.ne_empty e.symm

lemma Poly.incl (p : Poly P) (a : IsExposed ℝ P A) (b : IsExposed ℝ P B)
    (h : V A ⊆ B) : A ⊆ B := by
  rw [← p.hull a]
  obtain ⟨S,rfl⟩ := p
  exact convexHull_min h (b.convex (convex_convexHull ℝ _))

lemma support (h : IsExposed ℝ P A) (hz : z ∈ A) :
    ∃ f : StrongDual ℝ (E n), (∀ y ∈ A, f y = f z) ∧
      ∀ y ∈ P, y ∉ A → f y < f z := by
  obtain ⟨f,rfl⟩ := h ⟨z,hz⟩
  exact ⟨f, fun y hy => le_antisymm (hz.2 y hy.1) (hy.2 z hz.1),
    fun y hy hn => lt_of_not_ge fun e => hn ⟨hy,fun u hu => (hz.2 u hu).trans e⟩⟩

lemma flat (f : StrongDual ℝ (E n)) (hz : z ∈ A) (h : ∀ y ∈ A, f y = f z)
    (hx : x - z ∈ vectorSpan ℝ A) : f x = f z := by
  have hk : vectorSpan ℝ A ≤ LinearMap.ker f.toLinearMap := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hz]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change f (y - z) = 0
    rw [map_sub, h y hy, sub_self]
  exact sub_eq_zero.mp ((map_sub f x z).symm.trans (show f (x-z) = 0 from hk hx))

lemma rank_lt (a : IsExposed ℝ P A) (ha : A.Nonempty)
    (s : A ⊆ B) (b : B ⊆ P) (ne : ¬ B ⊆ A) : dim A < dim B := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨x,hx,hxa⟩ := Set.not_subset.mp ne
  obtain ⟨f,hf,lt⟩ := support a hz
  by_contra! le
  have eq := Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ s) le
  exact (lt x (b hx) hxa).ne (flat f hz hf (by rw [eq]; exact vsub_mem_vectorSpan ℝ hx (s hz)))

lemma Facet.maximal (a : Facet P A) (b : Facet P B) (h : A ⊆ B) : A = B := by
  by_contra ne
  have := rank_lt a.exp a.ne h b.exp.subset (fun s => ne (h.antisymm s))
  have := a.rank
  have := b.rank
  omega

lemma Facet.out (a : Facet P A) : ¬ P ⊆ A := by
  intro h
  have d := a.rank
  rw [a.exp.subset.antisymm h] at d
  omega

lemma Poly.extendFacet (p : Poly P) (a : IsExposed ℝ P A) (an : A.Nonempty)
    (hx : x ∈ P) (hxa : x ∉ A) : ∃ F, Facet P F ∧ A ⊆ F ∧ x ∉ F := by
  classical
  obtain ⟨z,hz⟩ := an
  obtain ⟨f,eq,lt⟩ := support a hz
  have gap := lt x hx hxa
  have hull := p.hull a
  obtain ⟨S,rfl⟩ := p
  obtain ⟨T,g,ub,cut,sub,span⟩ := saturated S x (f z - f x) (V A) f
    (fun y hy => by
      rw [add_sub_cancel]
      by_cases h : y ∈ A
      · exact (eq y h).le
      exact (lt y (subset_convexHull ℝ _ hy) h).le)
    (fun y hy => ⟨extremePoints_convexHull_subset
      (a.isExtreme.extremePoints_subset_extremePoints hy), by rw [add_sub_cancel, eq y hy.1]⟩)
  let F := convexHull ℝ (T : Set (E n))
  have ef := exposed_slice S T g _ ub cut
  have af : A ⊆ F := hull ▸ convexHull_mono sub
  have out : x ∉ F := by
    intro h
    have hg : F ⊆ {y | g y = g x + (f z - f x)} :=
      convexHull_min (fun y hy => ((cut y).mp hy).2)
        (convex_hyperplane g.toLinearMap.isLinear _)
    have e : g x = g x + (f z - f x) := hg h
    linarith only [e,gap]
  have fn : F.Nonempty := ⟨z,af hz⟩
  refine ⟨F, ⟨fn,ef,?_⟩, af, out⟩
  apply le_antisymm (rank_lt ef fn ef.subset Set.Subset.rfl (fun h => out (h hx)))
  unfold F
  rw [hull_dim,hull_dim]
  exact (Submodule.finrank_mono span).trans (finrank_vectorSpan_insert_le_set ℝ _ x)

/- A form constant on a facet and at one more point is constant throughout. -/
lemma Facet.flat (a : Facet P A) (hz : z ∈ A) (hx : x ∈ P) (out : x ∉ A)
    (f : StrongDual ℝ (E n)) (ha : ∀ y ∈ A, f y = f z) (e : f x = f z) :
    ∀ y ∈ P, f y = f z := by
  have s := Set.insert_subset hx a.exp.subset
  have d := rank_lt a.exp a.ne (Set.subset_insert x A) s
    (fun h => out (h (Set.mem_insert _ _)))
  have eq := Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ s)
    (show dim P ≤ dim (insert x A) from a.rank.ge.trans d)
  intro y hy
  apply CubeRecognition.flat f (Set.mem_insert_of_mem x hz) _ (by
    rw [eq]
    exact vsub_mem_vectorSpan ℝ hy (a.exp.subset hz))
  rintro u (rfl | hu)
  · exact e
  exact ha u hu

/- On a common ridge, match the third supporting form by a positive
combination of the first two. The two extra points determine the
coefficients, and the resulting equality rules out a third facet. -/
set_option maxHeartbeats 800000 in
lemma ridge_unique (f : Facet P F) (a : Facet P A) (b : Facet P B)
    (af : A ≠ F) (bf : B ≠ F) (r : Facet F (F ∩ A)) (e : F ∩ A = F ∩ B) :
    A = B := by
  by_contra ab
  obtain ⟨z,hz⟩ := r.ne
  have zb : z ∈ B := (show z ∈ F ∩ B from e ▸ hz).2
  obtain ⟨u,hu,ua⟩ := Set.not_subset.mp (fun h => af (f.maximal a h).symm : ¬ F ⊆ A)
  obtain ⟨v,hv,vb⟩ := Set.not_subset.mp (fun h => ab (a.maximal b h) : ¬ A ⊆ B)
  obtain ⟨w,hw,wf⟩ := Set.not_subset.mp (fun h => bf (b.maximal f h) : ¬ B ⊆ F)
  have ub : u ∉ B := fun h => ua (show u ∈ F ∩ A from e.symm ▸ And.intro hu h).2
  have vf : v ∉ F := fun h => vb (show v ∈ F ∩ B from e ▸ And.intro h hv).2
  obtain ⟨l,el,sl⟩ := support f.exp hz.1
  obtain ⟨g,eg,sg⟩ := support a.exp hz.2
  obtain ⟨h,eh,sh⟩ := support b.exp zb
  let c := (h z - h v) / (l z - l v)
  let d := (h z - h u) / (g z - g u)
  have lv := sub_pos.mpr (sl v (a.exp.subset hv) vf)
  have gu := sub_pos.mpr (sg u (f.exp.subset hu) ua)
  have cp : 0 < c := div_pos (sub_pos.mpr (sh v (a.exp.subset hv) vb)) lv
  have dp : 0 < d := div_pos (sub_pos.mpr (sh u (f.exp.subset hu) ub)) gu
  let q : StrongDual ℝ (E n) := h - c • l - d • g
  have ev (y) : q y = h y - c * l y - d * g y := rfl
  have er : ∀ y ∈ F ∩ A, q y = q z := by
    intro y hy
    rw [ev,ev,el y hy.1,eg y hy.2,eh y (show y ∈ F ∩ B from e ▸ hy).2]
  have eu : q u = q z := by
    rw [ev,ev,el u hu]
    have ed : d * (g z - g u) = h z - h u := div_mul_cancel₀ _ gu.ne'
    linarith only [ed]
  have ev' : q v = q z := by
    rw [ev,ev,eg v hv]
    have ec : c * (l z - l v) = h z - h v := div_mul_cancel₀ _ lv.ne'
    linarith only [ec]
  have ef := r.flat hz hu (fun h => ua h.2) q er eu
  have wp := b.exp.subset hw
  have ew := f.flat hz.1 (a.exp.subset hv) vf q ef ev' w wp
  have gw : g w ≤ g z := by
    by_cases wa : w ∈ A
    · exact (eg w wa).le
    exact (sg w wp wa).le
  rw [ev,ev,eh w hw] at ew
  linarith only [ew, mul_lt_mul_of_pos_left (sl w wp wf) cp,
    mul_le_mul_of_nonneg_left gw dp.le]

def NT (P : Set (E n)) : Prop :=
  ∀ A, A.Nonempty → IsExposed ℝ P A → dim A = 2 → (V A).ncard ≠ 3

def Paired (P : Set (E n)) : Prop :=
  ∀ F, Facet P F → (V F).ncard = 2 ^ dim F ∧
    ∃ G, Facet P G ∧ V G = V P \ F

lemma paired_of_count (p : Poly P) (nt : NT P) (hv : (V P).ncard = 2 ^ dim P) :
    Paired P := by
  obtain ⟨S,rfl⟩ := p
  intro F f
  obtain ⟨c,G,gn,ge,d,e⟩ := opposite S nt hv F f.ne f.exp f.rank
  exact ⟨c,G,⟨gn,ge,d ▸ f.rank⟩,e⟩

lemma Facet.cut (f : Facet P F) (a : IsExposed ℝ P A) : IsExposed ℝ F (F ∩ A) :=
  (f.exp.inter a).mono f.exp.subset Set.inter_subset_left

lemma cut_vertices (f : Facet P F) (a : IsExposed ℝ P A) :
    V (F ∩ A) = V F ∩ A := by
  rw [show V (F ∩ A) = (F ∩ A) ∩ V F from (f.cut a).isExtreme.extremePoints_eq]
  exact Set.ext fun y => ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩⟩

lemma proper_bound (p : Poly P) (pair : Paired P) (a : IsExposed ℝ P A)
    (ne : ¬ P ⊆ A) : 2 * (V A).ncard ≤ 2 ^ dim P ∧
      (A.Nonempty → 2 * (V A).ncard = 2 ^ dim P → Facet P A) := by
  by_cases an : A.Nonempty
  · obtain ⟨y,hy,ya⟩ := Set.not_subset.mp ne
    obtain ⟨F,f,af,-⟩ := p.extendFacet a an hy ya
    have c := (pair F f).1
    have cf : 2 * (V F).ncard = 2 ^ dim P := by rw [c,← f.rank,pow_succ']
    have sub : V A ⊆ V F :=
      (a.mono f.exp.subset af).isExtreme.extremePoints_subset_extremePoints
    have fin := (p.face f.exp).fin
    refine ⟨(Nat.mul_le_mul_left _ (Set.ncard_le_ncard sub fin)).trans cf.le, fun _ eq => ?_⟩
    have e := Set.eq_of_subset_of_ncard_le sub (by omega) fin
    rwa [show A = F from by rw [← p.hull a,e,p.hull f.exp]]
  · have hv : V A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => an ⟨y,hy.1⟩
    exact ⟨by simp [hv], fun h => (an h).elim⟩

/- Both halves of a cut on F are proper. Each has at most half
the vertices of F, so equality holds and the nonempty cut is a facet. -/
lemma trace_facet (p : Poly P) (pair : Paired P) (f : Facet P F)
    (pf : Paired F) (a : Facet P A) (af : A ≠ F) (hx : x ∈ V P)
    (xf : x ∈ F) (xa : x ∈ A) : Facet F (F ∩ A) := by
  obtain ⟨-,B,b,eb⟩ := pair A a
  have xb : x ∉ B := by
    intro h
    have hm : x ∈ V B := by
      rw [V,b.exp.isExtreme.extremePoints_eq]
      exact ⟨h,hx⟩
    rw [eb] at hm
    exact hm.2 xa
  have pa := p.face f.exp
  obtain ⟨ca,ha⟩ := proper_bound pa pf (f.cut a.exp)
    (fun h => af (f.maximal a (fun y hy => (h hy).2)).symm)
  have cb := (proper_bound pa pf (f.cut b.exp) (fun h => xb (h xf).2)).1
  have sd : V F ∩ B = V F \ A := by
    ext y
    have sub : V F ⊆ V P := f.exp.isExtreme.extremePoints_subset_extremePoints
    constructor
    · rintro ⟨hy,hyb⟩
      have h : y ∈ V B := by
        rw [V,b.exp.isExtreme.extremePoints_eq]
        exact ⟨hyb,sub hy⟩
      rw [eb] at h
      exact ⟨hy,h.2⟩
    · rintro ⟨hy,hn⟩
      have h : y ∈ V B := by rw [eb]; exact ⟨sub hy,hn⟩
      exact ⟨hy,h.1⟩
  apply ha ⟨x,xf,xa⟩
  rw [cut_vertices f b.exp,sd] at cb
  rw [cut_vertices f a.exp] at ca ⊢
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (V F) A pa.fin
  have c := (pair F f).1
  omega

/- Enumerate all facets through a fixed vertex with at most k slots.
Unused slots may repeat the first facet. -/
lemma enumerate (k : ℕ) (p : Poly P) (nt : NT P) (pair : Paired P)
    (hx : x ∈ V P) (dk : dim P = k) :
    ∃ D : Fin k → Set (E n), (∀ i, Facet P (D i)) ∧
      ∀ A, Facet P A → x ∈ A → ∃ i, D i = A := by
  classical
  induction k generalizing P with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun A a _ => ?_⟩
    have := a.rank
    omega
  | succ k ih =>
    have no : ¬ P ⊆ {x} := by
      intro h
      have hs : P.Subsingleton := fun _ hu _ hv => Set.subsingleton_singleton (h hu) (h hv)
      rw [dim, vectorSpan_of_subsingleton ℝ hs, finrank_bot] at dk
      omega
    obtain ⟨y,hy,yx⟩ := Set.not_subset.mp no
    obtain ⟨F,f,xf,-⟩ := p.extendFacet (p.vertex hx) (Set.singleton_nonempty x) hy yx
    have hxf := xf (Set.mem_singleton x)
    have vf : x ∈ V F := by
      rw [V,f.exp.isExtreme.extremePoints_eq]
      exact ⟨hxf,hx⟩
    have ntf : NT F := fun A hn he => nt A hn (p.lift f.exp he)
    have pf := p.face f.exp
    have pairF := paired_of_count pf ntf (pair F f).1
    obtain ⟨D,_,cover⟩ := ih pf ntf pairF vf (by have := f.rank; omega)
    have sel (i : Fin k) : ∃ B, Facet P B ∧
        ∀ A, Facet P A → A ≠ F → x ∈ A → F ∩ A = D i → B = A := by
      by_cases h : ∃ B, Facet P B ∧ B ≠ F ∧ x ∈ B ∧ F ∩ B = D i
      · obtain ⟨B,b,bf,xb,eb⟩ := h
        exact ⟨B,b,fun A a af _ ea => ridge_unique f b a bf af
          (trace_facet p pair f pairF b bf hx hxf xb) (eb.trans ea.symm)⟩
      · exact ⟨F,f,fun A a af xa ea => (h ⟨A,a,af,xa,ea⟩).elim⟩
    choose B hb using sel
    refine ⟨Fin.cases F B, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact f
      | succ j => exact (hb j).1
    intro A a xa
    by_cases af : A = F
    · exact ⟨0,af.symm⟩
    obtain ⟨i,hi⟩ := cover _ (trace_facet p pair f pairF a af hx hxf xa) ⟨hxf,xa⟩
    exact ⟨i.succ,(hb i).2 A a af xa hi.symm⟩

abbrev Bits (k : ℕ) := Fin k → Bool

/- A nonempty set of bit strings obtained by fixing some coordinates.
The separation formulation avoids choosing a list of fixed coordinates. -/
abbrev Boxes (k : ℕ) :=
  {s : Set (Bits k) // s.Nonempty ∧
    ∀ b, b ∉ s → ∃ i, ∀ c ∈ s, c i ≠ b i}

variable {k : ℕ}

lemma finite_cuts {ι : Type} (D : ι → Set (E n)) (h : ∀ i, IsExposed ℝ P (D i))
    (s : Finset ι) : IsExposed ℝ P {y ∈ P | ∀ i ∈ s, y ∈ D i} := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (IsExposed.refl (𝕜 := ℝ) P)
  | @insert i s _ ih =>
    have e : {y ∈ P | ∀ j ∈ insert i s, y ∈ D j} =
        D i ∩ {y ∈ P | ∀ j ∈ s, y ∈ D j} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.forall_mem_insert]
      tauto
    rw [e]
    exact (h i).inter ih

lemma box_iso (v : Bits k → E n) (vp : ∀ b, v b ∈ P)
    (side : ∀ (i : Fin k) (t : Bool), ∃ D, IsExposed ℝ P D ∧
      ∀ b, v b ∈ D ↔ b i = t)
    (hit : ∀ A : Faces P, ∃ b, v b ∈ A.val)
    (sep : ∀ (A : Faces P) (b), v b ∉ A.val → ∃ i, ∀ c, v c ∈ A.val → c i ≠ b i)
    (reflect : ∀ A B : Faces P, (∀ b, v b ∈ A.val → v b ∈ B.val) → A.val ⊆ B.val) :
    Nonempty (Faces P ≃o Boxes k) := by
  classical
  let f : Faces P → Boxes k := fun A =>
    ⟨{b | v b ∈ A.val}, hit A, sep A⟩
  have ord (A B : Faces P) : f A ≤ f B ↔ A ≤ B :=
    ⟨fun h => reflect A B (fun _ hb => h hb), fun h _ hb => h hb⟩
  have inj : Function.Injective f := fun A B e =>
    le_antisymm ((ord A B).mp e.le) ((ord B A).mp e.ge)
  have sur : Function.Surjective f := by
    intro s
    choose D hd mem using side
    let T := (Finset.univ : Finset (Fin k × Bool)).filter
      (fun j => ∀ b ∈ s.val, b j.1 = j.2)
    let A := {y ∈ P | ∀ j ∈ T, y ∈ D j.1 j.2}
    have ha : IsExposed ℝ P A :=
      finite_cuts (fun j : Fin k × Bool => D j.1 j.2) (fun j => hd _ _) T
    have eq (b) : v b ∈ A ↔ b ∈ s.val := by
      constructor
      · intro hb
        by_contra out
        obtain ⟨i,hi⟩ := s.property.2 b out
        have hj : (i,!b i) ∈ T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun c hc => ?_⟩
          change c i = !b i
          have := hi c hc
          cases h : b i <;> cases g : c i <;> simp_all only [Bool.not_false, Bool.not_true,
            Bool.false_eq_true, Bool.true_eq_false, ne_eq]
        have bad := (mem i (!b i) b).mp (hb.2 _ hj)
        cases h : b i <;> simp [h] at bad
      · intro hb
        exact ⟨vp b,fun j hj => (mem _ _ _).mpr ((Finset.mem_filter.mp hj).2 b hb)⟩
    obtain ⟨b,hb⟩ := s.property.1
    exact ⟨⟨A,⟨v b,(eq b).mpr hb⟩,ha⟩,Subtype.ext (Set.ext eq)⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f ⟨inj,sur⟩
           map_rel_iff' := fun {a b} => ord a b }⟩

lemma opposite_mem (b : Facet P B) (eq : V B = V P \ A)
    (hx : x ∈ V P) : x ∈ B ↔ x ∉ A := by
  have h : x ∈ B ↔ x ∈ V B := by
    rw [V,b.exp.isExtreme.extremePoints_eq]
    exact ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  rw [h,eq]
  exact ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩

set_option maxHeartbeats 1000000 in
lemma poly_boxes (p : Poly P) (nt : NT P) (pair : Paired P) (dk : dim P = k)
    (hv : (V P).ncard = 2 ^ k) : Nonempty (Faces P ≃o Boxes k) := by
  classical
  have hn : (V P).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hv]; positivity)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨D,fac,cover⟩ := enumerate k p nt pair hx dk
  let code : V P → Bits k := fun y i => decide (y.val ∈ D i)
  have test (y : V P) (i) : code y i = true ↔ y.val ∈ D i := by simp [code]
  have distinguish (A : Set (E n)) (a : IsExposed ℝ P A) (an : A.Nonempty)
      (y : V P) (out : y.val ∉ A) :
      ∃ i, ∀ z : V P, z.val ∈ A → code z i ≠ code y i := by
    obtain ⟨F,f,sub,yf⟩ := p.extendFacet a an y.property.1 out
    by_cases xf : x ∈ F
    · obtain ⟨i,hi⟩ := cover F f xf
      refine ⟨i,fun z hz e => yf ?_⟩
      rw [← hi,← test,← e,test,hi]
      exact sub hz
    obtain ⟨G,g,eg⟩ := (pair F f).2
    obtain ⟨i,hi⟩ := cover G g ((opposite_mem g eg hx).mpr xf)
    refine ⟨i,fun z hz e => (opposite_mem g eg z.property).mp ?_ (sub hz)⟩
    rw [← hi,← test,e,test,hi]
    exact (opposite_mem g eg y.property).mpr yf
  have inj : Function.Injective code := by
    intro y z eq
    by_contra ne
    obtain ⟨i,hi⟩ := distinguish {y.val} (p.vertex y.property) (Set.singleton_nonempty _) z
      (fun h => ne (Subtype.ext (Set.mem_singleton_iff.mp h).symm))
    exact hi y rfl (congrFun eq i)
  let := p.fin.fintype
  have card : Fintype.card (V P) = Fintype.card (Bits k) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hv]
    simp [Bits]
  let e := Equiv.ofBijective code ((Fintype.bijective_iff_injective_and_card code).mpr ⟨inj,card⟩)
  let v : Bits k → E n := fun b => (e.symm b).val
  have enc (b) : code (e.symm b) = b := e.apply_symm_apply _
  have dec (y : V P) : v (e y) = y.val := congrArg Subtype.val (e.symm_apply_apply _)
  have m (i) (b) : v b ∈ D i ↔ b i = true := by
    change (e.symm b).val ∈ D i ↔ _
    rw [← test,enc]
  apply box_iso v (fun b => (e.symm b).property.1)
  · intro i t
    cases t with
    | true => exact ⟨D i,(fac i).exp,m i⟩
    | false =>
      obtain ⟨G,g,eg⟩ := (pair _ (fac i)).2
      refine ⟨G,g.exp,fun b => ?_⟩
      have h : v b ∈ G ↔ v b ∉ D i := opposite_mem g eg (e.symm b).property
      rw [h,m]
      simp
  · intro A
    obtain ⟨y,hy⟩ := (p.face A.property.2).vne A.property.1
    let z : V P := ⟨y,A.property.2.isExtreme.extremePoints_subset_extremePoints hy⟩
    exact ⟨e z,by rw [dec]; exact hy.1⟩
  · intro A b h
    obtain ⟨i,hi⟩ := distinguish _ A.property.2 A.property.1 (e.symm b) h
    refine ⟨i,fun c hc => ?_⟩
    simpa only [enc] using hi (e.symm c) hc
  · intro A B h
    apply p.incl A.property.2 B.property.2
    intro y hy
    let z : V P := ⟨y,A.property.2.isExtreme.extremePoints_subset_extremePoints hy⟩
    have hh := h (e z)
    rw [dec] at hh
    exact hh hy.1

noncomputable def endpoint (t : Bool) : ℝ := if t then 1 else 0

lemma endpoint_inj : Function.Injective endpoint := by
  intro a b
  cases a <;> cases b <;> simp [endpoint]

noncomputable def corner (b : Bits k) : E k :=
  WithLp.toLp 2 fun i => endpoint (b i)

lemma corner_mem (b : Bits k) : corner b ∈ cube k := by
  intro i
  change endpoint (b i) ∈ Set.Icc (0 : ℝ) 1
  cases b i <;> simp [endpoint]

lemma cube_side (i : Fin k) (t : Bool) :
    ∃ D, IsExposed ℝ (cube k) D ∧ ∀ b : Bits k, corner b ∈ D ↔ b i = t := by
  let f : StrongDual ℝ (E k) := EuclideanSpace.proj i
  let u := corner (fun _ : Fin k => t)
  have hu := corner_mem (fun _ : Fin k => t)
  refine ⟨{y ∈ cube k | y i = endpoint t},?_,fun b => ?_⟩
  · intro _
    cases t with
    | true =>
      refine ⟨f,Set.ext fun y => ?_⟩
      change (y ∈ cube k ∧ y i = 1) ↔ y ∈ cube k ∧ ∀ z ∈ cube k, z i ≤ y i
      exact ⟨fun h => ⟨h.1,fun z hz => (hz i).2.trans h.2.ge⟩,
        fun h => ⟨h.1, le_antisymm (h.1 i).2 (h.2 u hu)⟩⟩
    | false =>
      refine ⟨-f,Set.ext fun y => ?_⟩
      change (y ∈ cube k ∧ y i = 0) ↔ y ∈ cube k ∧ ∀ z ∈ cube k, -z i ≤ -y i
      exact ⟨fun h => ⟨h.1,fun z hz => neg_le_neg (h.2.le.trans (hz i).1)⟩,
        fun h => ⟨h.1, le_antisymm (neg_le_neg_iff.mp (h.2 u hu)) (h.1 i).1⟩⟩
  · exact ⟨fun h => endpoint_inj h.2,fun e => ⟨corner_mem b,congrArg endpoint e⟩⟩

lemma expand_form (f : StrongDual ℝ (E k)) (y : E k) :
    f y = ∑ i, y i * f (EuclideanSpace.single i 1) := by
  have hy : (∑ i, y i • (EuclideanSpace.single i 1 : E k)) = y := by
    ext j
    change (EuclideanSpace.proj j : StrongDual ℝ (E k)) _ = y j
    rw [map_sum]
    simp
  calc
    f y = f (∑ i, y i • (EuclideanSpace.single i 1 : E k)) := congrArg f hy.symm
    _ = _ := by rw [map_sum]; simp

/- The nonzero coefficients of a supporting form specify exactly the
coordinates that are fixed throughout its maximizing face. -/
lemma cube_face (A : Faces (cube k)) :
    ∃ (s : Set (Fin k)) (t : Bits k), ∀ y : E k,
      y ∈ A.val ↔ y ∈ cube k ∧ ∀ i ∈ s, y i = endpoint (t i) := by
  classical
  obtain ⟨f,hf⟩ := A.property.2 A.property.1
  let a := fun i : Fin k => f (EuclideanSpace.single i 1)
  let t : Bits k := fun i => decide (0 < a i)
  let u := corner t
  have top (y : E k) (hy : y ∈ cube k) (i : Fin k) :
      y i * a i ≤ u i * a i := by
    change y i * a i ≤ endpoint (t i) * a i
    by_cases h : 0 < a i
    · rw [show endpoint (t i) = 1 by simp [endpoint,t,h]]
      exact mul_le_mul_of_nonneg_right (hy i).2 h.le
    · rw [show endpoint (t i) = 0 by simp [endpoint,t,h]]
      exact mul_le_mul_of_nonpos_right (hy i).1 (le_of_not_gt h)
  have mx (y : E k) (hy : y ∈ cube k) : f y ≤ f u := by
    rw [expand_form f y,expand_form f u]
    exact Finset.sum_le_sum fun i _ => top y hy i
  refine ⟨{i | a i ≠ 0},t,fun y => ?_⟩
  rw [hf]
  constructor
  · rintro ⟨hy,m⟩
    have e := le_antisymm (mx y hy) (m u (corner_mem t))
    rw [expand_form f y,expand_form f u] at e
    refine ⟨hy,fun i hi => ?_⟩
    have hi' := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun j _ => top y hy j)).mp e i (Finset.mem_univ i)
    exact mul_right_cancel₀ (show a i ≠ 0 from hi) hi'
  · rintro ⟨hy,h⟩
    have e : f y = f u := by
      rw [expand_form f y,expand_form f u]
      apply Finset.sum_congr rfl
      intro i _
      change y i * a i = u i * a i
      by_cases z : a i = 0
      · rw [z,mul_zero,mul_zero]
      rw [h i z]
      rfl
    exact ⟨hy, fun z hz => (mx z hz).trans e.ge⟩

lemma cube_boxes (k : ℕ) : Nonempty (Faces (cube k) ≃o Boxes k) := by
  classical
  apply box_iso corner corner_mem cube_side
  · intro A
    obtain ⟨s,t,h⟩ := cube_face A
    exact ⟨t,(h _).mpr ⟨corner_mem t,fun _ _ => rfl⟩⟩
  · intro A b out
    obtain ⟨s,t,h⟩ := cube_face A
    by_contra bad
    apply out
    refine (h _).mpr ⟨corner_mem b,fun i hi => ?_⟩
    by_contra ne
    apply bad
    refine ⟨i,fun c hc e => ne ?_⟩
    have ec : endpoint (c i) = endpoint (t i) := ((h _).mp hc).2 i hi
    rw [e] at ec
    exact ec
  · intro A B sub
    obtain ⟨s,t,h⟩ := cube_face A
    obtain ⟨r,u,g⟩ := cube_face B
    let b : Bits k := fun i => if i ∈ s then t i else !u i
    have ba : corner b ∈ A.val := (h _).mpr ⟨corner_mem b,fun i hi =>
      congrArg endpoint (show b i = t i by simp [b,hi])⟩
    have bb := ((g _).mp (sub b ba)).2
    intro y hy
    obtain ⟨yc,ey⟩ := (h y).mp hy
    refine (g y).mpr ⟨yc,fun i hi => ?_⟩
    have eq : b i = u i := endpoint_inj (bb i hi)
    by_cases si : i ∈ s
    · rw [ey i si]
      exact congrArg endpoint (by simpa [b,si] using eq)
    · simp [b,si] at eq

end CubeRecognition

open CubeRecognition

theorem OMA.solution : OMA.R_opg_cube_simplex_conjecture_R3.H3 := by
  intro k n S P _ dk nt hv opp
  have pair : Paired P := by
    intro F f
    obtain ⟨c,G,gn,ge,d,e⟩ := opp F f.ne f.exp f.rank
    exact ⟨c,G,⟨gn,ge,d ▸ f.rank⟩,e⟩
  obtain ⟨a⟩ := poly_boxes ⟨S,rfl⟩ nt pair dk hv
  obtain ⟨b⟩ := cube_boxes k
  exact ⟨a.trans b.symm⟩
