import FormalConjectures.Millennium.Poincare
import Mathlib

-- Reduction PoincareConjecture.poincare_conjecture.variants.dimension_four.R2 of PoincareConjecture — dimension four
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R2

open Topology Set Function
open scoped ContinuousMap

-- Source: M. H. Freedman, The topology of four-dimensional manifolds (1982)
-- https://doi.org/10.4310/jdg/1214437136
-- For the shrinking argument see Bing's criterion in Siebenmann, section 4
-- https://celebratio.org/Freedman_MH/article/752/
-- Here only pairwise separation of disjoint compact sets is required.


theorem separate_closed {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) :
    IsOpen {f : C(X,Y) | Disjoint (f '' A) (f '' B)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  obtain ⟨U,V,hU,hV,hfu,hfv,hd⟩ := normal_separation
    (hA.image f.continuous).isClosed (hB.image f.continuous).isClosed hf
  have hu := ContinuousMap.eventually_mapsTo (f := f) hA hU (mapsTo_iff_image_subset.mpr hfu)
  have hv := ContinuousMap.eventually_mapsTo (f := f) hB hV (mapsTo_iff_image_subset.mpr hfv)
  filter_upwards [hu, hv] with g hgu hgv
  exact hd.mono hgu.image_subset hgv.image_subset

theorem surj_closed {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y] :
    IsClosed {f : C(X,Y) | Surjective f} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  change ¬ Surjective f at hf
  unfold Surjective at hf
  push Not at hf
  obtain ⟨y, hy⟩ := hf
  have ha : MapsTo f univ ({y}ᶜ : Set Y) := fun x _ => hy x
  filter_upwards [ContinuousMap.eventually_mapsTo isCompact_univ isClosed_singleton.isOpen_compl ha]
    with g hg
  intro hs
  obtain ⟨x,hx⟩ := (show Surjective g from hs) y
  exact hg (mem_univ x) hx

-- Work inside a closed family of surjections. A countable basis reduces
-- injectivity to countably many open conditions on that family.
theorem homeo_of_dense_separations {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [MetricSpace Y] [CompleteSpace Y]
    (Z : Set C(X,Y)) (hz : IsClosed Z) (hne : Z.Nonempty)
    (hsur : ∀ f ∈ Z, Surjective f)
    (hd : ∀ A B : Set X, IsCompact A → IsCompact B → Disjoint A B →
      Dense {f : Z | Disjoint (f.val '' A) (f.val '' B)}) :
    Nonempty (X ≃ₜ Y) := by
  let : CompleteSpace Z := hz.completeSpace_coe
  let : Nonempty Z := hne.to_subtype
  obtain ⟨b, hc, _, hb⟩ := TopologicalSpace.exists_countable_basis X
  let I := {p : Set X × Set X | p ∈ b ×ˢ b ∧ Disjoint (closure p.1) (closure p.2)}
  have hi : I.Countable := (hc.prod hc).mono (fun _ h => h.1)
  let E := fun p : Set X × Set X =>
    {f : Z | Disjoint (f.val '' closure p.1) (f.val '' closure p.2)}
  have ho : ∀ p ∈ I, IsOpen (E p) := by
    intro p _
    exact (separate_closed (X := X) (Y := Y) (A := closure p.1) (B := closure p.2)
      isClosed_closure.isCompact isClosed_closure.isCompact).preimage continuous_subtype_val
  have hdense : ∀ p ∈ I, Dense (E p) :=
    fun p hp => hd _ _ isClosed_closure.isCompact isClosed_closure.isCompact hp.2
  obtain ⟨f, hf⟩ := (dense_biInter_of_isOpen ho hi hdense).nonempty
  have hinj : Injective f.val := by
    intro x y he
    by_contra h
    obtain ⟨U,V,hU,hV,hx,hy,hdUV⟩ := t2_separation h
    obtain ⟨A,hA,hxa,hau⟩ := hb.exists_closure_subset (hU.mem_nhds hx)
    obtain ⟨B,hB,hyb,hbv⟩ := hb.exists_closure_subset (hV.mem_nhds hy)
    have hp : (A,B) ∈ I := ⟨⟨hA,hB⟩, hdUV.mono hau hbv⟩
    have hdAB : Disjoint (f.val '' closure A) (f.val '' closure B) :=
      mem_iInter₂.mp hf (A,B) hp
    exact disjoint_left.mp hdAB ⟨x, subset_closure hxa, he⟩ ⟨y, subset_closure hyb, rfl⟩
  let e := Equiv.ofBijective f.val ⟨hinj, hsur f.val f.property⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) f.val.continuous⟩

theorem shrink_pairwise {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [MetricSpace Y] [CompleteSpace Y]
    (q : C(X,Y)) (hs : Surjective q)
    (h : ∀ A B : Set X, IsCompact A → IsCompact B → Disjoint A B → ∀ ε : ℝ, 0 < ε →
      ∃ g : X ≃ₜ X, (∀ x, dist (q (g x)) (q x) < ε) ∧
        Disjoint (q '' (g '' A)) (q '' (g '' B))) :
    Nonempty (X ≃ₜ Y) := by
  let T : (X ≃ₜ X) → C(X,Y) := fun e => ⟨q ∘ e, q.continuous.comp e.continuous⟩
  let Z := closure (range T)
  have hn : Z.Nonempty := ⟨_, subset_closure (mem_range_self (f := T) (Homeomorph.refl X))⟩
  have hz : Z ⊆ {f : C(X,Y) | Surjective f} := by
    refine closure_minimal ?_ surj_closed
    rintro _ ⟨e,rfl⟩
    exact hs.comp e.surjective
  apply homeo_of_dense_separations Z isClosed_closure hn (fun _ hf => hz hf)
  intro A B hA hB hd f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hp := half_pos hε
  obtain ⟨_,⟨e,rfl⟩,he⟩ := Metric.mem_closure_iff.mp f.property _ hp
  have hdis : Disjoint (e '' A) (e '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hba⟩
    exact disjoint_left.mp hd ha (e.injective hba ▸ hb)
  obtain ⟨g,hg,hpair⟩ := h _ _ (hA.image e.continuous) (hB.image e.continuous) hdis _ hp
  refine ⟨⟨T (e.trans g), subset_closure (mem_range_self _)⟩, ?_, ?_⟩
  · rw [image_image, image_image, image_image, image_image] at hpair
    exact hpair
  · change dist f.val (T (e.trans g)) < ε
    have hh : dist (T e) (T (e.trans g)) < ε / 2 := by
      rw [dist_comm]
      exact (ContinuousMap.dist_lt_iff hp).mpr fun x => hg (e x)
    exact lt_of_le_of_lt (dist_triangle _ (T e) _) ((add_lt_add he hh).trans_eq (add_halves _))

-- A chart in a compact Hausdorff space gives a quotient onto the one-point
-- compactification. The only potentially nontrivial fiber is over infinity.
theorem collapse_chart {E X : Type*} [TopologicalSpace E] [NoncompactSpace E]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] {a : E → X} (ha : IsOpenEmbedding a) :
    ∃ q : C(X,OnePoint E), Surjective q ∧
      (∀ x, x ∉ range a → q x = OnePoint.infty) ∧
      (∀ x y, x ∈ range a → q x = q y → x = y) := by
  classical
  let f : X → OnePoint E := fun x =>
    if hx : x ∈ range a then OnePoint.some (Classical.choose hx) else OnePoint.infty
  have hin (u : E) : f (a u) = OnePoint.some u := by
    have h : a u ∈ range a := mem_range_self u
    simp only [f, dif_pos h]
    exact congrArg _ (ha.injective (Classical.choose_spec h))
  have hout (x : X) (hx : x ∉ range a) : f x = OnePoint.infty := dif_neg hx
  have hp (V : Set (OnePoint E)) (hv : OnePoint.infty ∉ V) :
      f ⁻¹' V = a '' (OnePoint.some ⁻¹' V) := by
    ext x
    constructor
    · intro h
      have hx : x ∈ range a := by
        by_contra h'
        exact hv (hout x h' ▸ (show f x ∈ V from h))
      obtain ⟨u,rfl⟩ := hx
      refine ⟨u, ?_, rfl⟩
      change OnePoint.some u ∈ V
      rw [← hin]
      exact h
    · rintro ⟨u,hu,rfl⟩
      change f (a u) ∈ V
      rw [hin]
      exact hu
  have hc : Continuous f := by
    rw [continuous_def]
    intro V hV
    by_cases hv : OnePoint.infty ∈ V
    · apply isClosed_compl_iff.mp
      rw [← preimage_compl, hp Vᶜ (by simpa)]
      exact (((OnePoint.isOpen_iff_of_mem hv).mp hV).2.image ha.continuous).isClosed
    · rw [hp V hv]
      exact ha.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem hv).mp hV)
  have hn : range a ≠ univ := by
    intro he
    apply noncompact_univ E
    apply ha.isEmbedding.isCompact_iff.mpr
    rw [image_univ, he]
    exact isCompact_univ
  obtain ⟨x,hx⟩ := nonempty_compl.mpr hn
  refine ⟨⟨f,hc⟩, ?_, hout, ?_⟩
  · intro y
    induction y using OnePoint.rec with
    | infty => exact ⟨x,hout x hx⟩
    | coe u => exact ⟨a u, hin u⟩
  · rintro _ y ⟨u,rfl⟩ he
    change f (a u) = f y at he
    rw [hin] at he
    by_cases hy : y ∈ range a
    · obtain ⟨v,rfl⟩ := hy
      rw [hin] at he
      exact congrArg a (OnePoint.coe_injective he)
    · exact (OnePoint.coe_ne_infty u (he.trans (hout y hy))).elim

theorem obstruction {E X S : Type*} [TopologicalSpace E] [ContractibleSpace E]
    [TopologicalSpace X] [TopologicalSpace S] (e : X ≃ₕ S) (hs : ¬ ContractibleSpace S)
    {a : E → X} (ha : IsEmbedding a) (g : X ≃ₜ X) :
    ¬ g '' range e.invFun ⊆ range a := by
  intro h
  have hex (x : S) : ∃ u, a u = g (e.invFun x) := h ⟨_, mem_range_self x, rfl⟩
  choose u hu using hex
  have hc : Continuous u := by
    rw [ha.continuous_iff, show a ∘ u = g ∘ e.invFun from funext hu]
    exact g.continuous.comp e.invFun.continuous
  let v : C(E,X) := ⟨g.symm ∘ a, g.symm.continuous.comp ha.continuous⟩
  have hfac : v.comp ⟨u,hc⟩ = e.invFun := by
    ext x
    change g.symm (a (u x)) = e.invFun x
    rw [hu, g.symm_apply_apply]
  have hnull : (v.comp ⟨u,hc⟩).Nullhomotopic :=
    ((id_nullhomotopic E).comp_left ⟨u,hc⟩).comp_right v
  rw [hfac] at hnull
  obtain ⟨p,hp⟩ := hnull.comp_right e.toFun
  exact hs ((contractible_iff_id_nullhomotopic S).mpr ⟨p,e.right_inv.symm.trans hp⟩)

theorem compact_of_moving {E X S : Type*} [MetricSpace E] [ProperSpace E] [Zero E]
    [ContractibleSpace E] [TopologicalSpace X] [TopologicalSpace S] [CompactSpace S]
    (e : X ≃ₕ S) (hs : ¬ ContractibleSpace S) {a : E → X} (ha : IsEmbedding a)
    (move : ∀ K : Set X, IsCompact K → ∀ r : ℝ, 0 < r →
      K ∪ a '' Metric.closedBall 0 r ≠ univ →
      ∃ g : X ≃ₜ X, EqOn g id (a '' Metric.closedBall 0 r) ∧ g '' K ⊆ range a) :
    CompactSpace X := by
  have hk := isCompact_range e.invFun.continuous
  by_cases h : range e.invFun ∪ a '' Metric.closedBall 0 1 = univ
  · apply isCompact_univ_iff.mp
    rw [← h]
    exact hk.union ((isCompact_closedBall _ _).image ha.continuous)
  obtain ⟨g,_,hg⟩ := move _ hk 1 zero_lt_one h
  exact (obstruction e hs ha g hg).elim

theorem close_by_fixing {E X Y : Type*} [MetricSpace E] [Zero E]
    [TopologicalSpace X] [CompactSpace X] [MetricSpace Y] {a : E → X} (ha : IsEmbedding a)
    (q : C(X,Y)) (z : Y) (hz : ∀ x, x ∉ range a → q x = z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : X ≃ₜ X, EqOn g id (a '' Metric.closedBall 0 r) →
      ∀ x, dist (q (g x)) (q x) < ε := by
  let F := q ⁻¹' (Metric.ball z (ε/2))ᶜ
  have hf : IsCompact F := (Metric.isOpen_ball.isClosed_compl.preimage q.continuous).isCompact
  have hfs : F ⊆ range a := by
    intro x hx
    by_contra h
    exact hx (by rw [hz x h]; exact Metric.mem_ball_self (half_pos hε))
  have hc : IsCompact (a ⁻¹' F) := by
    rw [ha.isCompact_iff, image_preimage_eq_of_subset hfs]
    exact hf
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro g hg x
  have fixed (y : X) (hy : y ∈ F) : g y = y := by
    obtain ⟨u,rfl⟩ := hfs hy
    exact hg ⟨u, Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hy), rfl⟩
  by_cases he : g x = x
  · simpa [he] using hε
  have h0 : x ∉ F := fun hx => he (fixed x hx)
  have h1 : g x ∉ F := fun hx => he (g.injective (fixed (g x) hx))
  have hx : dist (q x) z < ε / 2 := Metric.mem_ball.mp (not_not.mp h0)
  have hy : dist (q (g x)) z < ε / 2 := Metric.mem_ball.mp (not_not.mp h1)
  exact lt_of_le_of_lt (dist_triangle_right _ _ z) ((add_lt_add hy hx).trans_eq (add_halves _))

theorem recognize {E X Y : Type*} [MetricSpace E] [Zero E] [NoncompactSpace E]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MetricSpace Y] [CompleteSpace Y] {a : E → X} (ha : IsOpenEmbedding a)
    (H : OnePoint E ≃ₜ Y)
    (move : ∀ K : Set X, IsCompact K → ∀ r : ℝ, 0 < r →
      K ∪ a '' Metric.closedBall 0 r ≠ univ →
      ∃ g : X ≃ₜ X, EqOn g id (a '' Metric.closedBall 0 r) ∧ g '' K ⊆ range a) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨f,hs,hout,hin⟩ := collapse_chart ha
  let q : C(X,Y) := ⟨H ∘ f, H.continuous.comp f.continuous⟩
  have hz (x : X) (hx : x ∉ range a) : q x = H OnePoint.infty := congrArg H (hout x hx)
  apply shrink_pairwise q (H.surjective.comp hs)
  intro A B hA hB hd ε hε
  obtain ⟨r,hr,hfix⟩ := close_by_fixing ha.isEmbedding q _ hz ε hε
  let D := a '' Metric.closedBall 0 r
  have step (K L : Set X) (hk : IsCompact K) (hdkl : Disjoint K L) (h : K ∪ D ≠ univ) :
      ∃ g : X ≃ₜ X, (∀ x, dist (q (g x)) (q x) < ε) ∧
        Disjoint (q '' (g '' K)) (q '' (g '' L)) := by
    obtain ⟨g,hg,hgk⟩ := move K hk r hr h
    refine ⟨g,hfix g hg,disjoint_image_image ?_⟩
    intro x hx y hy he
    have heq := hin x y (hgk hx) (H.injective he)
    exact disjoint_left.mp (disjoint_image_of_injective g.injective hdkl) hx (heq.symm ▸ hy)
  by_cases h : A ∪ D = univ
  · have hnall : range a ≠ univ := by
      intro he
      apply noncompact_univ E
      apply ha.isEmbedding.isCompact_iff.mpr
      rw [image_univ,he]
      exact isCompact_univ
    obtain ⟨p,hp⟩ := nonempty_compl.mpr hnall
    have hn : p ∉ D := fun hD => hp (image_subset_range _ _ hD)
    have ha' : p ∈ A := (show p ∈ A ∪ D from h.symm ▸ mem_univ p).resolve_right hn
    have hb' : B ∪ D ≠ univ := by
      intro hb
      have : p ∈ B ∪ D := by rw [hb]; exact mem_univ p
      exact disjoint_left.mp hd ha' (this.resolve_right hn)
    obtain ⟨g,hg,hsep⟩ := step B A hB hd.symm hb'
    exact ⟨g,hg,hsep.symm⟩
  · exact step A B hA hd h

-- Standard topological input, independent of the moving condition.
def H1 : Prop :=
  ¬ ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

-- Relative engulfing. A compact K can be moved into the chart while
-- fixing a closed coordinate ball, provided their union omits a point.
def H2 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 →
    ∃ a : EuclideanSpace ℝ (Fin 4) → M, IsOpenEmbedding a ∧
      ∀ K : Set M, IsCompact K → ∀ r : ℝ, 0 < r →
        K ∪ a '' Metric.closedBall 0 r ≠ univ →
        ∃ g : M ≃ₜ M, EqOn g id (a '' Metric.closedBall 0 r) ∧ g '' K ⊆ range a

theorem main : H1 → H2 →
    type_of% @PoincareConjecture.poincare_conjecture.variants.dimension_four := by
  intro hs hm M _ _ _ e
  obtain ⟨a,ha,h⟩ := hm M e
  let : CompactSpace M := compact_of_moving e hs ha.isEmbedding h
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M
  exact recognize ha (onePointEquivSphereOfFinrankEq (by simp)) h

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R2
