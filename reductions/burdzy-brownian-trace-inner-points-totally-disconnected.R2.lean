import OMAStatements.S_burdzy_brownian_trace_inner_points_totally_disconnected
import Mathlib

/-!
# Burdzy 2(ii): compact cuts and a countable graph of empty balls

Only a countable time skeleton is used in the remaining probabilistic
question. The seed of a chain may depend on the contact point but must
stay fixed at every approximation scale. Requiring just arbitrary nearby
empty balls would not detect a single complementary component.
-/

-- Credit: @kumagi
-- See also the problem notes on closures of complementary components.
-- Source: https://sites.math.washington.edu/~burdzy/open_mathjax.php
namespace OMA.R_burdzy_brownian_trace_inner_points_totally_disconnected_R2
open OMA.S_burdzy_brownian_trace_inner_points_totally_disconnected
open MeasureTheory ProbabilityTheory Set TopologicalSpace Metric
open scoped NNReal Classical

/-- Deterministic reconstruction from an arbitrary dense set of centers. -/
def H1 : Prop := ∀ (A : Set Plane) (z : ℕ → Plane), DenseRange z →
    let U := fun i : ℕ × ℚ =>
      if Disjoint (ball (z i.1) (i.2 : ℝ)) A then ball (z i.1) (i.2 : ℝ) else ∅
    let edge := fun i j => (U i ∩ U j).Nonempty
    InnerTracePoints (closure A) = closure A \ (⋃ i, ⋃ (_ : (U i).Nonempty), closure (⋃ j, ⋃ (_ : Relation.ReflTransGen edge i j), U j))

/-- For compact subsets in the closure of the observations, seek two
proper closed pieces whose overlap is reached in the empty-ball graph. -/
def H2 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ᵐ ω ∂P,
    let t := fun q : ℚ => min (1 : ℝ≥0) (Real.toNNReal (q : ℝ))
    let A := range (fun q => (X (t q) ω, Y (t q) ω))
    let z := denseSeq Plane
    let U := fun i : ℕ × ℚ =>
      if Disjoint (ball (z i.1) (i.2 : ℝ)) A then ball (z i.1) (i.2 : ℝ) else ∅
    let edge := fun i j => (U i ∩ U j).Nonempty
    ∀ C : Set Plane, C ⊆ closure A → IsCompact C → C.Nontrivial →
      ∃ F G : Set Plane, IsClosed F ∧ IsClosed G ∧ C ⊆ F ∪ G ∧
        ¬C ⊆ F ∧ ¬C ⊆ G ∧
        ∀ r : (ℕ × ℚ) → ℕ, ∃ L : Finset ((ℕ × ℚ) × (ℕ × ℚ)),
          (∀ e ∈ L, (U e.1).Nonempty ∧ Relation.ReflTransGen edge e.1 e.2) ∧
          C ∩ (F ∩ G) ⊆ ⋃ e ∈ L, thickening (1 / ((r e.1 : ℝ) + 1)) (U e.2)

section
variable {ι : Type} (U : ι → Set Plane) (O : Set Plane)
  (op : ∀ i, IsOpen (U i)) (pc : ∀ i, IsPreconnected (U i))
  (cover : (⋃ i, U i) = O)

include cover in
lemma member {i : ι} {x : Plane} (hx : x ∈ U i) : x ∈ O := by
  rw [← cover]
  exact mem_iUnion.mpr ⟨i, hx⟩

include pc cover in
lemma along {x : Plane} {i j : ι} (hx : x ∈ U i)
    (path : Relation.ReflTransGen (fun a b => (U a ∩ U b).Nonempty) i j) :
    U j ⊆ connectedComponentIn O x := by
  induction path with
  | refl => exact (pc i).subset_connectedComponentIn hx (fun _ h => member U O cover h)
  | @tail a b _ edge ih =>
    obtain ⟨y, ya, yb⟩ := edge
    rw [connectedComponentIn_eq (ih ya)]
    exact (pc b).subset_connectedComponentIn yb (fun _ h => member U O cover h)

include op cover in
lemma back {x : Plane} {i : ι} (hx : x ∈ U i) :
    connectedComponentIn O x ⊆
      ⋃ j, ⋃ (_ : Relation.ReflTransGen (fun a b => (U a ∩ U b).Nonempty) i j), U j := by
  let R := Relation.ReflTransGen (fun a b => (U a ∩ U b).Nonempty) i
  let V := ⋃ j, ⋃ (_ : R j), U j
  let W := ⋃ j, ⋃ (_ : ¬R j), U j
  have hv : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => op j
  have hw : IsOpen W := isOpen_iUnion fun j => isOpen_iUnion fun _ => op j
  have h : O ⊆ V ∪ W := by
    rw [← cover]
    apply iUnion_subset
    intro j y hy
    by_cases r : R j
    · exact Or.inl (mem_iUnion₂.mpr ⟨j,r,hy⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,r,hy⟩)
  have hdis : Disjoint V W := by
    rw [Set.disjoint_left]
    intro y yv yw
    obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp yv
    obtain ⟨k,hk,hz⟩ := mem_iUnion₂.mp yw
    exact hk (Relation.ReflTransGen.tail hj ⟨y,hy,hz⟩)
  have xv : x ∈ V := mem_iUnion₂.mpr ⟨i, Relation.ReflTransGen.refl, hx⟩
  intro y hy
  rcases h (connectedComponentIn_subset O x hy) with yv|yw
  · exact yv
  · obtain ⟨w,_,wv,ww⟩ := isPreconnected_connectedComponentIn V W hv hw
      ((connectedComponentIn_subset O x).trans h)
      ⟨x,mem_connectedComponentIn (member U O cover hx),xv⟩ ⟨y,hy,yw⟩
    exact (Set.disjoint_left.mp hdis wv ww).elim

include op pc cover in
theorem graph_component {x : Plane} {i : ι} (hx : x ∈ U i) :
    connectedComponentIn O x =
      ⋃ j, ⋃ (_ : Relation.ReflTransGen (fun a b => (U a ∩ U b).Nonempty) i j), U j := by
  apply Subset.antisymm (back U O op cover hx)
  exact iUnion₂_subset fun _ h => along U O pc cover hx h

end

lemma avoid {A V : Set Plane} (op : IsOpen V) (d : Disjoint V A) :
    V ⊆ (closure A)ᶜ := by
  intro x hx h
  have e := op.inter_closure (show x ∈ V ∩ closure A from ⟨hx,h⟩)
  rw [disjoint_iff_inter_eq_empty.mp d, closure_empty] at e
  exact e

lemma ballCover (A : Set Plane) {z : ℕ → Plane} (hz : DenseRange z) :
    (⋃ i : ℕ × ℚ, if Disjoint (ball (z i.1) (i.2 : ℝ)) A
        then ball (z i.1) (i.2 : ℝ) else ∅) = (closure A)ᶜ := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro i
    split
    · exact avoid isOpen_ball (by assumption)
    · exact empty_subset _
  intro x hx
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
  obtain ⟨k,hk⟩ := hz.exists_dist_lt x (by linarith : 0 < r/3)
  obtain ⟨q,hq,qh⟩ := exists_rat_btwn (show dist x (z k) < r - dist x (z k) by linarith)
  have ok : Disjoint (ball (z k) (q : ℝ)) A := by
    rw [Set.disjoint_left]
    intro y hy ya
    have yx : dist y x < r := by
      rw [mem_ball] at hy
      linarith [dist_triangle y (z k) x, dist_comm x (z k)]
    exact sub (mem_ball.mpr yx) (subset_closure ya)
  refine mem_iUnion.mpr ⟨(k,q), ?_⟩
  rw [if_pos ok]
  exact mem_ball.mpr hq

/-- On the closed trace, meeting a closed hole is precisely meeting
its frontier. No regularity of the frontier is needed. -/
theorem reconstruct : H1 := by
  intro A z hz
  let U := fun i : ℕ × ℚ =>
      if Disjoint (ball (z i.1) (i.2 : ℝ)) A then ball (z i.1) (i.2 : ℝ) else ∅
  let edge := fun i j => (U i ∩ U j).Nonempty
  have op (i) : IsOpen (U i) := by
    unfold U
    split
    · exact isOpen_ball
    · exact isOpen_empty
  have pc (i) : IsPreconnected (U i) := by
    unfold U
    split
    · exact isPreconnected_ball
    · exact isPreconnected_empty
  have cv : (⋃ i, U i) = (closure A)ᶜ := ballCover A hz
  have holes :
      (⋃ x ∈ (closure A)ᶜ, closure (connectedComponentIn (closure A)ᶜ x)) =
      ⋃ i, ⋃ (_ : (U i).Nonempty), closure (⋃ j, ⋃ (_ : Relation.ReflTransGen edge i j), U j) := by
    apply Subset.antisymm
    · apply iUnion₂_subset
      intro x hx
      rw [← cv] at hx
      obtain ⟨i,hx⟩ := mem_iUnion.mp hx
      rw [graph_component U _ op pc cv hx]
      exact fun _ h => mem_iUnion₂.mpr ⟨i,⟨x,hx⟩,h⟩
    · apply iUnion₂_subset
      intro i hi
      obtain ⟨x,hx⟩ := hi
      rw [← graph_component U _ op pc cv hx]
      exact fun _ h => mem_iUnion₂.mpr ⟨x,member U _ cv hx,h⟩
  change InnerTracePoints (closure A) = closure A \ (⋃ i, ⋃ (_ : (U i).Nonempty), closure (⋃ j, ⋃ (_ : Relation.ReflTransGen edge i j), U j))
  rw [← holes]
  ext y
  simp only [InnerTracePoints, mem_sdiff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨hy,no⟩
    refine ⟨hy,?_⟩
    intro x hx hit
    have h : y ∉ connectedComponentIn (closure A)ᶜ x :=
      fun inC => connectedComponentIn_subset _ _ inC hy
    exact no x hx ⟨hit,fun hi => h (interior_subset hi)⟩
  · exact fun h => ⟨h.1, fun x hx hf => h.2 x hx (frontier_subset_closure hf)⟩

lemma sample {f : ℝ≥0 → Plane} (hf : Continuous f) :
    closure (range fun q : ℚ => f (min 1 (Real.toNNReal (q : ℝ)))) =
      f '' Icc 0 1 := by
  let g : ℝ → Plane := fun x => f (min 1 (Real.toNNReal x))
  have cg : Continuous g := by unfold g; fun_prop
  apply Subset.antisymm
  · apply closure_minimal _ (isCompact_Icc.image hf).isClosed
    rintro _ ⟨q,rfl⟩
    exact ⟨_,⟨by positivity,min_le_left _ _⟩,rfl⟩
  rintro _ ⟨t,ht,rfl⟩
  have d : (t : ℝ) ∈ closure (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast _
  have h := cg.continuousOn.image_closure (mem_image_of_mem g d)
  rw [← Set.range_comp] at h
  simpa only [g, Real.toNNReal_coe, min_eq_right ht.2, Function.comp_def] using h

/-- If the part outside D is not dense in C, cut across a missing
neighborhood. This also takes care of an empty or singleton remainder. -/
lemma missing {C D : Set Plane} (multi : C.Nontrivial)
    (gap : ¬ C ⊆ closure (C \ D)) :
    ∃ F G : Set Plane, IsClosed F ∧ IsClosed G ∧ C ⊆ F ∪ G ∧
        ¬C ⊆ F ∧ ¬C ⊆ G ∧ C ∩ (F ∩ G) ⊆ D := by
  obtain ⟨x,hx,hout⟩ := not_subset.mp gap
  obtain ⟨y,hy,ne⟩ := multi.exists_ne x
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hout
  obtain ⟨s,hs,lt⟩ := exists_between (lt_min hr (dist_pos.mpr ne))
  obtain ⟨sr,sy⟩ := lt_min_iff.mp lt
  refine ⟨{w | dist w x ≤ s}, {w | s ≤ dist w x},
    isClosed_le (by fun_prop) continuous_const, isClosed_le continuous_const (by fun_prop),
    fun w _ => le_total (dist w x) s, fun h => sy.not_ge (h hy), ?_, ?_⟩
  · intro h
    have : s ≤ dist x x := h hx
    rw [dist_self] at this
    exact hs.not_ge this
  · rintro w ⟨wc,ws,_⟩
    by_contra out
    exact sub (mem_ball.mpr (lt_of_le_of_lt ws sr)) (subset_closure ⟨wc,out⟩)

/-- A compact test suffices even when the connected
counterexample is not closed and contains no nontrivial compact arc. -/
theorem compactCuts {T D : Set Plane} (compact : IsCompact T) :
    IsTotallyDisconnected (T \ D) ↔
    ∀ C : Set Plane, C ⊆ T → IsCompact C → C.Nontrivial →
      ∃ F G : Set Plane, IsClosed F ∧ IsClosed G ∧ C ⊆ F ∪ G ∧
        ¬C ⊆ F ∧ ¬C ⊆ G ∧ C ∩ (F ∩ G) ⊆ D := by
  constructor
  · intro td C sub _ multi
    by_cases dense : C ⊆ closure (C \ D)
    · have bad : ¬ IsPreconnected (C \ D) := by
        intro pre
        have small := td (C \ D) (sdiff_subset_sdiff sub Subset.rfl) pre
        exact multi.not_subsingleton (small.closure.anti dense)
      rw [isPreconnected_iff_subset_of_disjoint_closed] at bad
      push Not at bad
      obtain ⟨F,G,hF,hG,cover,sep,nf,ng⟩ := bad
      refine ⟨F,G,hF,hG,dense.trans (closure_minimal cover (hF.union hG)),
        fun h => nf (sdiff_subset.trans h), fun h => ng (sdiff_subset.trans h), ?_⟩
      rintro x ⟨xc,both⟩
      by_contra xd
      have : x ∈ (C \ D) ∩ (F ∩ G) := ⟨⟨xc,xd⟩,both⟩
      rw [sep] at this
      exact this
    · exact missing multi dense
  · intro cuts S sub pre
    by_contra large
    have st : closure S ⊆ T := closure_minimal (sub.trans sdiff_subset) compact.isClosed
    have multi := (Set.not_subsingleton_iff.mp large).mono (subset_closure : S ⊆ closure S)
    obtain ⟨F,G,hF,hG,cov,nf,ng,contact⟩ :=
      cuts _ st (compact.of_isClosed_subset isClosed_closure st) multi
    have sep : S ∩ (F ∩ G) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun _ h => (sub h.1).2 (contact ⟨subset_closure h.1,h.2⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp pre F G hF hG
      (subset_closure.trans cov) sep with left|right
    · exact nf (closure_minimal left hF)
    · exact ng (closure_minimal right hG)

/-- Independent radii at all seeds are essential. The reverse implication
uses one diagonal choice of radii at a point missed by every closed region. -/
theorem finiteContact {ι : Type} (U : ι → Set Plane) (edge : ι → ι → Prop)
    {K : Set Plane} (compact : IsCompact K) :
    (K ⊆ ⋃ i, ⋃ (_ : (U i).Nonempty), closure (⋃ j, ⋃ (_ : Relation.ReflTransGen edge i j), U j)) ↔
    ∀ r : ι → ℕ, ∃ L : Finset (ι × ι),
          (∀ e ∈ L, (U e.1).Nonempty ∧ Relation.ReflTransGen edge e.1 e.2) ∧
          K ⊆ ⋃ e ∈ L, thickening (1 / ((r e.1 : ℝ) + 1)) (U e.2) := by
  constructor
  · intro cover r
    let good := {e : ι × ι | (U e.1).Nonempty ∧ Relation.ReflTransGen edge e.1 e.2}
    let V := fun e : ι × ι => thickening (1 / ((r e.1 : ℝ) + 1)) (U e.2)
    have sub : K ⊆ ⋃ e ∈ good, V e := by
      intro x hx
      obtain ⟨i,hi,cl⟩ := mem_iUnion₂.mp (cover hx)
      obtain ⟨y,hy,lt⟩ := Metric.mem_closure_iff.mp cl (1 / ((r i : ℝ) + 1)) (by positivity)
      obtain ⟨j,path,mem⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨(i,j),⟨hi,path⟩,Metric.mem_thickening_iff.mpr ⟨y,mem,lt⟩⟩
    obtain ⟨s,ss,fin,cov⟩ := compact.elim_finite_subcover_image (b := good) (c := V)
      (fun _ _ => Metric.isOpen_thickening) sub
    refine ⟨fin.toFinset, fun e he => ss (fin.mem_toFinset.mp he), ?_⟩
    simpa only [fin.mem_toFinset, V] using cov
  · intro responses x hx
    by_contra miss
    have sizes (i : ι) : ∃ n : ℕ, (U i).Nonempty →
        ∀ j, Relation.ReflTransGen edge i j →
          x ∉ thickening (1 / ((n : ℝ)+1)) (U j) := by
      by_cases hi : (U i).Nonempty
      · have outside : x ∉ closure (⋃ j, ⋃ (_ : Relation.ReflTransGen edge i j), U j) :=
          fun h => miss (mem_iUnion₂.mpr ⟨i,hi,h⟩)
        rw [Metric.mem_closure_iff] at outside
        push Not at outside
        obtain ⟨δ,hδ,away⟩ := outside
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
        refine ⟨n, ?_⟩
        intro _ j path h
        obtain ⟨y,hy,lt⟩ := Metric.mem_thickening_iff.mp h
        exact (lt.trans hn).not_ge (away y (mem_iUnion₂.mpr ⟨j,path,hy⟩))
      · exact ⟨0, fun h => (hi h).elim⟩
    choose r hr using sizes
    obtain ⟨L,ok,sub⟩ := responses r
    obtain ⟨e,he,hit⟩ := mem_iUnion₂.mp (sub hx)
    exact hr e.1 (ok e he).1 e.2 (ok e he).2 hit

/-- Compact overlap makes it possible to use finitely many reached
balls for each prescribed accuracy profile. -/
theorem finiteCuts {A : Set Plane} (compact : IsCompact (closure A))
    (U : (ℕ × ℚ) → Set Plane) (edge : (ℕ × ℚ) → (ℕ × ℚ) → Prop) :
    IsTotallyDisconnected (closure A \ (⋃ i, ⋃ (_ : (U i).Nonempty), closure (⋃ j, ⋃ (_ : Relation.ReflTransGen edge i j), U j))) ↔
    ∀ C : Set Plane, C ⊆ closure A → IsCompact C → C.Nontrivial →
      ∃ F G : Set Plane, IsClosed F ∧ IsClosed G ∧ C ⊆ F ∪ G ∧
        ¬C ⊆ F ∧ ¬C ⊆ G ∧
        ∀ r : (ℕ × ℚ) → ℕ, ∃ L : Finset ((ℕ × ℚ) × (ℕ × ℚ)),
          (∀ e ∈ L, (U e.1).Nonempty ∧ Relation.ReflTransGen edge e.1 e.2) ∧
          C ∩ (F ∩ G) ⊆ ⋃ e ∈ L, thickening (1 / ((r e.1 : ℝ) + 1)) (U e.2) := by
  rw [compactCuts compact]
  constructor
  · intro cuts C sub cc more
    obtain ⟨F,G,hf,hg,cov,nf,ng,contact⟩ := cuts C sub cc more
    exact ⟨F,G,hf,hg,cov,nf,ng,(finiteContact U edge (cc.inter_right (hf.inter hg))).mp contact⟩
  · intro cuts C sub cc more
    obtain ⟨F,G,hf,hg,cov,nf,ng,cert⟩ := cuts C sub cc more
    exact ⟨F,G,hf,hg,cov,nf,ng,(finiteContact U edge (cc.inter_right (hf.inter hg))).mpr cert⟩

theorem pathwise (recovery : H1) {Ω : Type} (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (cx : Continuous (X · ω)) (cy : Continuous (Y · ω)) :
    IsTotallyDisconnected (InnerTracePoints (Trace X Y ω)) ↔
    let t := fun q : ℚ => min (1 : ℝ≥0) (Real.toNNReal (q : ℝ))
    let A := range (fun q => (X (t q) ω, Y (t q) ω))
    let z := denseSeq Plane
    let U := fun i : ℕ × ℚ =>
      if Disjoint (ball (z i.1) (i.2 : ℝ)) A then ball (z i.1) (i.2 : ℝ) else ∅
    let edge := fun i j => (U i ∩ U j).Nonempty
    ∀ C : Set Plane, C ⊆ closure A → IsCompact C → C.Nontrivial →
      ∃ F G : Set Plane, IsClosed F ∧ IsClosed G ∧ C ⊆ F ∪ G ∧
        ¬C ⊆ F ∧ ¬C ⊆ G ∧
        ∀ r : (ℕ × ℚ) → ℕ, ∃ L : Finset ((ℕ × ℚ) × (ℕ × ℚ)),
          (∀ e ∈ L, (U e.1).Nonempty ∧ Relation.ReflTransGen edge e.1 e.2) ∧
          C ∩ (F ∩ G) ⊆ ⋃ e ∈ L, thickening (1 / ((r e.1 : ℝ) + 1)) (U e.2) := by
  let f := fun t => (X t ω,Y t ω)
  have cf : Continuous f := cx.prodMk cy
  let t := fun q : ℚ => min (1 : ℝ≥0) (Real.toNNReal (q : ℝ))
  let A := range (fun q => (X (t q) ω, Y (t q) ω))
  have eq : closure A = Trace X Y ω := sample cf
  have comp : IsCompact (closure A) := by
    rw [eq]
    exact isCompact_Icc.image cf
  rw [← eq, recovery A _ (denseRange_denseSeq Plane)]
  exact finiteCuts comp _ _

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_brownian_trace_inner_points_totally_disconnected.main := by
  intro reconstruction cuts Ω m P prob X Y bx by' indep
  filter_upwards [bx.cont, by'.cont, cuts Ω P X Y bx by' indep] with ω cx cy cert
  exact (pathwise reconstruction X Y ω cx cy).mpr cert

theorem equivalence : (type_of% @OMA.S_burdzy_brownian_trace_inner_points_totally_disconnected.main) ↔ H2 := by
  refine ⟨?_, main reconstruct⟩
  intro h Ω m P prob X Y bx by' indep
  filter_upwards [bx.cont, by'.cont, h Ω P X Y bx by' indep] with ω cx cy td
  exact (pathwise reconstruct X Y ω cx cy).mp td

end OMA.R_burdzy_brownian_trace_inner_points_totally_disconnected_R2
