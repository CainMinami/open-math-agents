import OMAReductions.R_mo_454499_R1_H1_R1

/-
The closed sum theorem for two metrizable subspaces.

We use the normed-space case of J. Dugundji, An extension of Tietze's
theorem (1951), Theorem 4.1, proved below using convex selection.
https://msp.org/pjm/1951/1-3/pjm-v1-n3-p04-s.pdf

Both pieces embed into real normed spaces by distance functions. Each
embedding extends over the other piece from the closed intersection.
An extra real coordinate records membership in each piece.
-/

namespace OMA.ClosedSum

open Set Filter Topology TopologicalSpace Metric
open scoped ENNReal

section Extension

variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous map from a closed subset of a metric space into a real
normed space extends continuously into the convex hull of the original
range. No completeness assumption on the target is needed. -/
theorem dugundji {S : Set M} (hs : IsClosed S) (hne : S.Nonempty) {f : S → E}
    (hf : Continuous f) :
    ∃ F : M → E, Continuous F ∧ (∀ x : S, F x = f x) ∧ range F ⊆ convexHull ℝ (range f) := by
  classical
  -- Away from S allow convex combinations of values at nearby points of S.
  let near (y : ↥(Sᶜ : Set M)) : Set S :=
    {z | dist (y : M) (z : M) < 2 * infDist y.val S}
  let t (y : ↥(Sᶜ : Set M)) := convexHull ℝ (f '' near y)
  have localChoice (y : ↥(Sᶜ : Set M)) : ∃ v : E, ∀ᶠ u in 𝓝 y, v ∈ t u := by
    have hp : 0 < infDist y.val S := (hs.notMem_iff_infDist_pos hne).mp y.2
    obtain ⟨z, hz, hd⟩ := (infDist_lt_iff hne).mp
      (show infDist y.val S < 2 * infDist y.val S by linarith)
    refine ⟨f ⟨z, hz⟩, ?_⟩
    have h₁ : Continuous (fun u : ↥(Sᶜ : Set M) => dist (u : M) z) :=
      continuous_subtype_val.dist continuous_const
    have h₂ : Continuous (fun u : ↥(Sᶜ : Set M) => 2 * infDist u.val S) :=
      continuous_const.mul ((continuous_infDist_pt S).comp continuous_subtype_val)
    filter_upwards [h₁.continuousAt.eventually_lt h₂.continuousAt hd] with u hu
    exact subset_convexHull ℝ (f '' near u) ⟨⟨z, hz⟩, hu, rfl⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := t) (fun _ => convex_convexHull _ _) localChoice
  let F (x : M) : E := if hx : x ∈ S then f ⟨x, hx⟩ else g ⟨x, hx⟩
  have onS (x : S) : F x = f x := dif_pos x.2
  have offS (x : ↥(Sᶜ : Set M)) : F x = g x := dif_neg x.2
  have hull : range F ⊆ convexHull ℝ (range f) := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ S
    · exact subset_convexHull ℝ _ ⟨⟨x, hx⟩, (onS ⟨x, hx⟩).symm⟩
    · let u : ↥(Sᶜ : Set M) := ⟨x, hx⟩
      rw [show F x = g u from offS u]
      exact convexHull_mono (image_subset_range f (near u)) (hg u)
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, onS, hull⟩
  intro x
  by_cases hx : x ∈ S
  · -- Each contributing z is within 3 dist(y,x) of x.
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (hf.continuousAt (x := ⟨x, hx⟩)) ε hε
    refine ⟨δ / 3, by positivity, ?_⟩
    intro y hy
    rw [show F x = f ⟨x, hx⟩ from onS ⟨x, hx⟩]
    by_cases hyS : y ∈ S
    · rw [show F y = f ⟨y, hyS⟩ from onS ⟨y, hyS⟩]
      exact hball (show dist y x < δ by linarith)
    · let u : ↥(Sᶜ : Set M) := ⟨y, hyS⟩
      have sub : f '' near u ⊆ ball (f ⟨x, hx⟩) ε := by
        rintro _ ⟨z, hz, rfl⟩
        change dist y (z : M) < 2 * infDist y S at hz
        apply mem_ball.mpr
        apply hball
        change dist (z : M) x < δ
        linarith [infDist_le_dist_of_mem (x := y) hx, dist_triangle (z : M) y x,
          dist_comm y (z : M)]
      rw [show F y = g u from offS u]
      exact mem_ball.mp (convexHull_min sub (convex_ball _ _) (hg u))
  · have hcont : ContinuousOn F Sᶜ := by
      rw [continuousOn_iff_continuous_domRestrict,
        show (Sᶜ : Set M).domRestrict F = ⇑g from funext offS]
      exact g.continuous
    exact hcont.continuousAt (hs.isOpen_compl.mem_nhds hx)

lemma extend {S : Set M} (hs : IsClosed S) {f : S → E} (hf : Continuous f) :
    ∃ F : M → E, Continuous F ∧ ∀ x : S, F x = f x := by
  by_cases hne : S.Nonempty
  · obtain ⟨F, hF, he, _⟩ := dugundji hs hne hf
    exact ⟨F, hF, he⟩
  · exact ⟨fun _ => 0, continuous_const, fun x => (hne ⟨x, x.2⟩).elim⟩

end Extension

section DistanceFunctions

open scoped lp

/-- The Kuratowski distance embedding, indexed by the entire space.
Subtract one fixed distance function so each difference is bounded. -/
theorem distance_embedding (M : Type*) [MetricSpace M] :
    ∃ j : M → ℓ^∞(M, ℝ), Isometry j := by
  rcases isEmpty_or_nonempty M with hempty | hM
  · exact ⟨fun _ => 0, fun x => (hempty.false x).elim⟩
  obtain ⟨o⟩ := hM
  let j (x : M) : ℓ^∞(M, ℝ) :=
    ⟨fun z => dist x z - dist o z, by
      apply memℓp_infty
      refine ⟨dist x o, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact abs_dist_sub_le x o z⟩
  have eval (x y z : M) : ‖(j x - j y) z‖ = |dist x z - dist y z| := by
    change |(dist x z - dist o z) - (dist y z - dist o z)| = _
    rw [sub_sub_sub_cancel_right]
  refine ⟨j, Isometry.of_dist_eq fun x y => ?_⟩
  rw [dist_eq_norm]
  apply le_antisymm
  · refine lp.norm_le_of_forall_le dist_nonneg fun z => ?_
    rw [eval]
    exact abs_dist_sub_le x y z
  · have lo := lp.norm_apply_le_norm ENNReal.top_ne_zero (j x - j y) y
    rwa [eval, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at lo

/-- Every closed set in a metric space is exactly the zero set of a
continuous real function. This also handles disjoint pieces. -/
lemma detector {M : Type*} [MetricSpace M] {S : Set M} (h : IsClosed S) :
    ∃ u : M → ℝ, Continuous u ∧ ∀ x, u x = 0 ↔ x ∈ S := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ => 1, continuous_const, by simp⟩
  · exact ⟨fun x => infDist x S, continuous_infDist_pt S,
      fun _ => (h.mem_iff_infDist_zero hs).symm⟩

end DistanceFunctions

section Gluing

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- Paste two continuous maps on a closed cover, retaining both restriction formulas. -/
lemma paste {Y : Type*} [TopologicalSpace Y] (ha : IsClosed A) (hb : IsClosed B)
    (cover : A ∪ B = univ) {f : A → Y} {g : B → Y}
    (hf : Continuous f) (hg : Continuous g)
    (agree : ∀ (x : X) (a : x ∈ A) (b : x ∈ B), f ⟨x, a⟩ = g ⟨x, b⟩) :
    ∃ F : X → Y, Continuous F ∧ (∀ x : A, F x = f x) ∧ (∀ x : B, F x = g x) := by
  classical
  have outside (x : X) (h : x ∉ A) : x ∈ B :=
    (show x ∈ A ∪ B from cover.symm ▸ mem_univ x).resolve_left h
  let F (x : X) := if a : x ∈ A then f ⟨x, a⟩ else g ⟨x, outside x a⟩
  have fa (x : A) : F x = f x := dif_pos x.2
  have fb (x : B) : F x = g x := by
    by_cases hx : x.val ∈ A
    · exact (fa ⟨x, hx⟩).trans (agree x hx x.2)
    · exact dif_neg hx
  have ca : ContinuousOn F A := by
    rw [continuousOn_iff_continuous_domRestrict, show A.domRestrict F = f from funext fa]
    exact hf
  have cb : ContinuousOn F B := by
    rw [continuousOn_iff_continuous_domRestrict, show B.domRestrict F = g from funext fb]
    exact hg
  refine ⟨F, ?_, fa, fb⟩
  rw [← continuousOn_univ, ← cover]
  exact ca.union_of_isClosed cb ha hb

/-- Extend a given map on the first piece to the whole space, and
simultaneously record the first piece as a zero set. -/
lemma extend_piece [MetrizableSpace B] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ha : IsClosed A) (hb : IsClosed B)
    (cover : A ∪ B = univ) {j : A → E} (hj : Continuous j) :
    ∃ F : X → E × ℝ, Continuous F ∧
      (∀ x : A, (F x).1 = j x) ∧ (∀ x, (F x).2 = 0 ↔ x ∈ A) := by
  let := metrizableSpaceMetric B
  let S : Set B := (Subtype.val : B → X) ⁻¹' A
  have hs : IsClosed S := ha.preimage continuous_subtype_val
  let toA : S → A := fun y => ⟨y.val.val, y.property⟩
  have hto : Continuous toA :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  obtain ⟨g, hg, hge⟩ := extend hs (hj.comp hto)
  obtain ⟨u, hu, hu0⟩ := detector hs
  have eqn (x : X) (a : x ∈ A) (b : x ∈ B) :
      (j ⟨x, a⟩, (0 : ℝ)) = (g ⟨x, b⟩, u ⟨x, b⟩) :=
    Prod.ext (hge ⟨⟨x, b⟩, a⟩).symm ((hu0 ⟨x, b⟩).mpr a).symm
  obtain ⟨F, hF, fa, fb⟩ := paste ha hb cover (hj.prodMk (continuous_const (y := (0 : ℝ))))
    (hg.prodMk hu) eqn
  refine ⟨F, hF, fun x => congrArg Prod.fst (fa x), ?_⟩
  intro x
  rcases (show x ∈ A ∪ B from cover.symm ▸ mem_univ x) with a | b
  · exact iff_of_true (congrArg Prod.snd (fa ⟨x, a⟩)) a
  · exact (congrArg (fun z => z.2 = 0) (fb ⟨x, b⟩)).to_iff.trans (hu0 ⟨x, b⟩)

open scoped lp

/-- For each open U the map for the first piece detects membership
in U on A, and accepts every point outside A. -/
lemma open_tests [MetrizableSpace A] [MetrizableSpace B] (ha : IsClosed A) (hb : IsClosed B)
    (cover : A ∪ B = univ) :
    ∃ F : X → ℓ^∞(A, ℝ) × ℝ, Continuous F ∧
      ∀ U : Set X, IsOpen U → ∃ W, IsOpen W ∧ F ⁻¹' W = U ∪ Aᶜ := by
  let := metrizableSpaceMetric A
  obtain ⟨j, hj⟩ := distance_embedding A
  obtain ⟨F, hF, hjF, hzero⟩ := extend_piece ha hb cover hj.continuous
  refine ⟨F, hF, ?_⟩
  intro U hU
  obtain ⟨V, hV, hpre⟩ := hj.isEmbedding.isInducing.isOpen_iff.mp
    (hU.preimage (continuous_subtype_val (p := fun x => x ∈ A)))
  refine ⟨Prod.fst ⁻¹' V ∪ Prod.snd ⁻¹' {t : ℝ | t ≠ 0},
    (hV.preimage continuous_fst).union (isOpen_ne.preimage continuous_snd), ?_⟩
  ext x
  change ((F x).1 ∈ V ∨ (F x).2 ≠ 0) ↔ x ∈ U ∨ x ∉ A
  by_cases hx : x ∈ A
  · have test : j ⟨x, hx⟩ ∈ V ↔ x ∈ U := Set.ext_iff.mp hpre ⟨x, hx⟩
    rw [show (F x).1 = j ⟨x, hx⟩ from hjF ⟨x, hx⟩, test, ne_eq, hzero]
  · exact iff_of_true (.inr (mt (hzero x).mp hx)) (.inr hx)

/-- Closed sum theorem. The two tests together recover every open set,
so the product map induces the original topology. The cover itself
implies that singletons are closed. -/
theorem closed_sum [MetrizableSpace A] [MetrizableSpace B]
    (ha : IsClosed A) (hb : IsClosed B) (cover : A ∪ B = univ) : MetrizableSpace X := by
  obtain ⟨F, hF, hA⟩ := open_tests ha hb cover
  obtain ⟨G, hG, hB⟩ := open_tests hb ha ((union_comm B A).trans cover)
  let H := fun x => (F x, G x)
  have hi : IsInducing H := by
    apply (isInducing_iff H).mpr
    apply TopologicalSpace.ext
    funext U
    apply propext
    rw [isOpen_induced_iff]
    constructor
    · intro hU
      obtain ⟨V, hV, eqV⟩ := hA U hU
      obtain ⟨W, hW, eqW⟩ := hB U hU
      refine ⟨V ×ˢ W, hV.prod hW, ?_⟩
      change (F ⁻¹' V) ∩ (G ⁻¹' W) = U
      rw [eqV, eqW, ← union_inter_distrib_left, ← compl_union, cover, compl_univ, union_empty]
    · rintro ⟨W, hW, rfl⟩
      exact hW.preimage (hF.prodMk hG)
  have : T1Space X := by
    constructor
    intro x
    rcases (show x ∈ A ∪ B from cover.symm ▸ mem_univ x) with a | b
    · simpa using ha.isClosedMap_subtype_val {⟨x, a⟩} isClosed_singleton
    · simpa using hb.isClosedMap_subtype_val {⟨x, b⟩} isClosed_singleton
  exact hi.isEmbedding.metrizableSpace

end Gluing
end OMA.ClosedSum

theorem OMA.solution : OMA.R_mo_454499_R1_H1_R1.H2 := by
  intro X t h A B ha hb cover ma mb
  exact OMA.ClosedSum.closed_sum ha hb cover
