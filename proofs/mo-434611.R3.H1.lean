import OMAReductions.R_mo_434611_R3
import Mathlib

/-!
# Attained Gromov-Hausdorff distances and compactness, for graph metrics and some bounded spaces

X attains its distance to Z if some pair of isometric embeddings into a common metric space minimizes the Hausdorff
distance of the images; the value may be infinite. MathOverflow question 434611 asks: if X is compact, Y is complete, and
Y attains its distance to every complete Z to which X attains its distance, must Y be compact? This file proves that
the answer is yes when Y belongs to one of the following four classes.
(a) The vertices of a connected, locally finite graph with a positive multiple of the path metric.
(b) The vertices of a tree of infinite diameter with a positive multiple of the path metric.
(c) Spaces with at most two positive distances.
(d) Spaces with finitely many positive distances, all of them in [s, 2s] for some s > 0.
The general question is not treated.

Outline. Suppose Y is infinite, and X is compact and nonempty. (An empty X is replaced by one point.)
1. Limit. Let the distances between distinct points of B be at least b, and let 0 < t < b. If for every δ > 0 some map from A
   onto B changes distances by at most t + δ, and A and B attain their distance, then some map from A onto B changes
   distances by at most t. A second statement gives a way to show that X attains its distance to a test space.
2. Edge, Graph. For an unbounded graph metric replace the two ends a, b of an edge by a small block of points. X attains its
   distance to this test space, so Y does too. Statement 1 gives a map from the vertices other than a and b to Y that
   preserves distances and whose image contains every vertex except possibly one vertex p; the distance of an image to
   p is the smaller of the distances to a and b, or one more. In a locally finite graph this map produces a ball of
   radius two with fewer vertices than the smallest one. In a tree it contradicts that a-b is a bridge.
3. Finite. In the cases (c) and (d) a space with two distances of ratio greater than 2 is ultrametric and is covered by the
   reduction mo-434611.R2. In the other cases let s be the smallest distance; all distances are at most 2s, and for some
   r > s no distance lies strictly between s and r. Y has no finite colouring in which all distances between points of
   the same colour are less than 2s.
4. Force, Class. If Y contains finitely many anchors and an infinite sequence, with all distances between different
   anchors and from anchors to the sequence greater than s, then Y can be divided into one class more than there are
   anchors, with distances greater than s between classes. It follows that Y has one of two structures: a set of the
   same cardinality as Y with all distances equal to s, or a fan, that is, an infinite sequence of points at mutual
   distances greater than s and a set of the same cardinality as Y at distances greater than s from the sequence.
5. Match. Also, Y can be divided into pairs such that the pairs at distance s are as many as the points of Y, or Y has a
   fan in which the distances inside the large set are greater than s too.
6. Cap, Low, High. Further test spaces to which X attains its distance exclude each combination. The first structure in 4 would give
   a finite colouring excluded by 3. The pairs in 5 imply that every point has a point at distance s, and then a fan is
   impossible. A fan of the second kind in 5 is impossible without this.

CREDIT
The lemmas in the namespace Ghd.GapProbe are copied from the merged reduction mo-434611.R2 submitted by
JohnnyHBomb (mathematics and Lean there by Astra, OpenAI Codex), which credits earlier ideas of mariebks and alinamuliak in
the site's discussion of the problem. It contains the ultrametric case and the tools for approximate maps, coloured blocks
and attainment at infinite distance. They are collected below in the structure R2. The rest: proof and Lean text of the parts by GPT-6.3 Astra; assembly by Claude Opus 5.6.
-/

section
namespace Ghd.GapProbe

open OMA.S_mo_434611 Set Metric Filter
open scoped Topology ENNReal

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- A correspondence can have a dense first projection. -/
lemma upperDense {P : Type} [Nonempty P] (f : P → X) (g : P → Z)
    (sf : DenseRange f) (sg : Function.Surjective g)
    (r : ℝ) (rp : 0 < r)
    (dis : ∀ p q, |dist (f p) (f q) - dist (g p) (g q)| ≤ 2*r) :
    ∃ e : CommonEmbedding X Z, separation e ≤ ENNReal.ofReal r := by
  let _ : MetricSpace (X ⊕ Z) := glueMetricApprox f g r rp dis
  let e : CommonEmbedding X Z :=
    ⟨X ⊕ Z, inferInstance, Sum.inl, Sum.inr, Isometry.of_dist_eq (fun _ _ => rfl),
      Isometry.of_dist_eq (fun _ _ => rfl)⟩
  have point (p : P) : edist (e.left (f p)) (e.right (g p)) = ENNReal.ofReal r := by
    rw [edist_dist]
    exact congrArg ENNReal.ofReal (glueDist_glued_points f g r p)
  have inc : range e.left ⊆ closure (range (e.left ∘ f)) := by
    rintro _ ⟨x,rfl⟩
    exact sf.induction_on (p := fun x => e.left x ∈ closure (range (e.left ∘ f)))
      x (isClosed_closure.preimage e.left_isometry.continuous)
      (fun i => subset_closure (mem_range_self i))
  have eq : closure (range e.left) = closure (range (e.left ∘ f)) :=
    le_antisymm (closure_minimal inc isClosed_closure) (closure_mono (range_comp_subset_range _ _))
  refine ⟨e,?_⟩
  change hausdorffEDist (range e.left) (range e.right) ≤ _
  rw [← hausdorffEDist_closure_left, eq, hausdorffEDist_closure_left]
  apply hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨p,rfl⟩
    exact ⟨_,mem_range_self (g p),(point p).le⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨p,rfl⟩ := sg z
    exact ⟨_,mem_range_self p, by rw [edist_comm]; exact (point p).le⟩

lemma near (e : CommonEmbedding X Z) (t : ℝ) (h : separation e < ENNReal.ofReal t) :
    letI := e.metric
    (∀ x, ∃ z, dist (e.left x) (e.right z) < t) ∧
    (∀ z, ∃ x, dist (e.left x) (e.right z) < t) := by
  let _ := e.metric
  have hh : hausdorffEDist (range e.left) (range e.right) < ENNReal.ofReal t := h
  constructor
  · intro x
    obtain ⟨_,⟨z,rfl⟩,hz⟩ :=
      exists_edist_lt_of_hausdorffEDist_lt (mem_range_self x) hh
    exact ⟨z, by simpa [edist_dist] using ENNReal.toReal_lt_of_lt_ofReal hz⟩
  · intro z
    rw [hausdorffEDist_comm] at hh
    obtain ⟨_,⟨x,rfl⟩,hx⟩ :=
      exists_edist_lt_of_hausdorffEDist_lt (mem_range_self z) hh
    exact ⟨x, by rw [edist_comm] at hx
                 simpa [edist_dist] using ENNReal.toReal_lt_of_lt_ofReal hx⟩

lemma cross (e : CommonEmbedding X Z) (r : ℝ) (x y : X) (z w : Z) :
    letI := e.metric
    dist (e.left x) (e.right z) < r → dist (e.left y) (e.right w) < r →
      dist x y < dist z w + 2*r ∧ dist z w < dist x y + 2*r := by
  let _ := e.metric
  intro hx hy
  have a := dist_triangle4 (e.left x) (e.right z) (e.right w) (e.left y)
  have b := dist_triangle4 (e.right z) (e.left x) (e.left y) (e.right w)
  rw [e.left_isometry.dist_eq, e.right_isometry.dist_eq, dist_comm (e.right w)] at a
  rw [e.left_isometry.dist_eq, e.right_isometry.dist_eq, dist_comm (e.right z)] at b
  constructor <;> linarith

lemma optimalLimit [Nonempty Y] [Nonempty Z] (t : ℝ) (ht : 0 < t)
    (approx : ∀ δ : ℝ, 0 < δ → ∃ (P : Type) (_ : Nonempty P) (f : P → Y) (g : P → Z),
      Function.Surjective f ∧ Function.Surjective g ∧
      ∀ p q, |dist (f p) (f q) - dist (g p) (g q)| ≤ t + δ)
    (att : AchievesDistance Y Z) :
    ∃ e : CommonEmbedding Y Z, ∀ r : ℝ, t < 2*r → separation e < ENNReal.ofReal r := by
  obtain ⟨e,best⟩ := att
  refine ⟨e,fun r hr => ?_⟩
  obtain ⟨s,ls,sr⟩ := exists_between (show t/2 < r by linarith)
  have sp : 0 < s := by linarith
  obtain ⟨P,np,f,g,sf,sg,bound⟩ := approx (2*s-t) (by linarith)
  obtain ⟨u,hu⟩ := upperDense f g sf.denseRange sg s sp (by
    intro p q
    simpa only [add_sub_cancel] using (bound p q).trans (show t + (2*s-t) ≤ 2*s by linarith))
  exact (best u).trans_lt (hu.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg sp.le).mpr sr))

lemma colors (X : Type) [MetricSpace X] [CompactSpace X] (t : ℝ) (ht : 0 < t) :
    ∃ (m : ℕ) (_ : 0 < m) (c : X → ℕ), (∀ x, c x < m) ∧
      ∀ x y, c x = c y → dist x y < t := by
  classical
  obtain ⟨A,_,fa,cover⟩ := isCompact_univ.finite_cover_balls
    (X := X) (show 0 < t/2 by positivity)
  have hit (x : X) : ∃ a : A, dist x a.val < t/2 := by
    obtain ⟨u,hu,hx⟩ := Set.mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨⟨u,hu⟩, hx⟩
  choose q hq using hit
  let _ : Fintype A := fa.fintype
  let c := Fintype.equivFin A
  refine ⟨Fintype.card A + 1, by omega, fun x => (c (q x)).val,
    fun x => (c (q x)).isLt.trans (Nat.lt_succ_self _), ?_⟩
  intro x y he
  have eq : q x = q y := c.injective (Fin.ext he)
  have h := hq x
  rw [eq] at h
  linarith [hq y, dist_triangle_right x y (q y).val]

lemma packing [CompactSpace X] (e : CommonEmbedding X Z) (r b : ℝ)
    (he : separation e < ENNReal.ofReal r)
    (spread : ∀ d < b, ∃ z : ℕ → Z, ∀ i j, i ≠ j → d ≤ dist (z i) (z j)) :
    b ≤ 2*r := by
  classical
  let _ := e.metric
  by_contra! small
  obtain ⟨d,rd,db⟩ := exists_between small
  obtain ⟨z,hz⟩ := spread d db
  obtain ⟨m,_,c,hc,close⟩ := colors X (d-2*r) (by linarith)
  choose x hx using (near e r he).2
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i => (⟨c (x (z i)),hc _⟩ : Fin m))
  have q := close (x (z i)) (x (z j)) (congrArg Fin.val eq)
  linarith [(cross e r _ _ _ _ (hx (z i)) (hx (z j))).2, hz i j ne]

lemma emptyAttains (X Z : Type) [MetricSpace X] [MetricSpace Z] [IsEmpty X] [Nonempty Z] :
    AchievesDistance X Z := by
  let e : CommonEmbedding X Z :=
    ⟨Z, inferInstance, isEmptyElim, id, Isometry.of_dist_eq (fun x _ => isEmptyElim x), isometry_id⟩
  refine ⟨e, fun b => ?_⟩
  let _ := b.metric
  have ht : separation b = ⊤ := by
    change hausdorffEDist (range b.left) (range b.right) = ⊤
    rw [hausdorffEDist_comm, Set.range_eq_empty b.left, hausdorffEDist_empty (range_nonempty _)]
  rw [ht]
  exact le_top

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- Use a positive lower bound off the diagonal to obtain completeness. -/
lemma uniformlyDiscrete {A : Type} [MetricSpace A] {s : ℝ} (hs : 0 < s)
    (sep : ∀ x y : A, x ≠ y → s ≤ dist x y) : CompleteSpace A := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro w hw
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp hw s hs
  refine ⟨w N, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with i hi
  exact Classical.byContradiction fun h => (hn N le_rfl i hi).not_ge (sep (w N) (w i) h)

/-- A block has m colors. Within a color distances approach t strictly from
below. Different colors have distance t. An entire copy of Y can be placed
at nearly maximal distance from every other point. -/
lemma makeBlock (Y : Type) [Nonempty Y] (m : ℕ) (hm : 0 < m)
    (t : ℝ) (ht : 0 < t) :
    ∃ (W : Type) (_ : Nonempty W) (_ : MetricSpace W) (c : W → ℕ),
      (∀ w, c w < m) ∧ (∀ j < m, ∃ w, c w = j) ∧
      (∀ u v : W, dist u v ≤ t) ∧
      (∀ u v : W, u ≠ v → t/2 ≤ dist u v) ∧
      (∀ u v : W, dist u v < t ↔ c u = c v) ∧
      ∀ δ : ℝ, 0 < δ → ∃ f : Y → W, Function.Injective f ∧
        ∀ y w, w ≠ f y → t-δ ≤ dist (f y) w := by
  classical
  let W := Fin m × ℕ × Y
  let color (w : W) := w.1.val
  let h (w : W) := t - t/2 * (1/((w.2.1 : ℝ)+1))
  have hb (w : W) : t/2 ≤ h w ∧ h w < t := by
    have pos : 0 < 1/((w.2.1 : ℝ)+1) := by positivity
    have ub : 1/((w.2.1 : ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    unfold h
    constructor <;> nlinarith
  let d (x y : W) : ℝ := if x = y then 0 else if color x = color y then max (h x) (h y) else t
  have b (x y) (xy : x ≠ y) : t/2 ≤ d x y ∧ d x y ≤ t := by
    unfold d
    rw [if_neg xy]
    split
    · exact ⟨(hb x).1.trans (le_max_left _ _), max_le (hb x).2.le (hb y).2.le⟩
    · exact ⟨by linarith, le_rfl⟩
  have cap (x y) : d x y ≤ t := by
    by_cases e : x = y
    · simp [e,d,ht.le]
    exact (b x y e).2
  have tri (x y z) : d x z ≤ d x y + d y z := by
    by_cases e : x = y
    · simp [e,d]
    by_cases f : y = z
    · simp [f,d]
    linarith [(b x y e).1,(b y z f).1, cap x z]
  let mW : MetricSpace W := {
    dist := d
    dist_self := fun x => by simp [d]
    dist_comm := fun x y => by simp only [d, @eq_comm _ x y, @eq_comm _ (color x) (color y),max_comm (h x)]
    dist_triangle := tri
    eq_of_dist_eq_zero := fun {x y} e => by
      by_contra ne
      linarith [(b x y ne).1] }
  let z : Fin m := ⟨0,hm⟩
  let y₀ := Classical.choice ‹Nonempty Y›
  refine ⟨W,⟨(z,0,y₀)⟩,mW,color,fun w => w.1.isLt,fun j hj => ⟨(⟨j,hj⟩,0,y₀),rfl⟩,
    cap,fun u v ne => (b _ _ ne).1,?_,?_⟩
  · intro x y
    change d x y < t ↔ _
    by_cases e : x = y
    · simp [d,e,ht]
    unfold d
    rw [if_neg e]
    split
    · rename_i hxy
      exact iff_of_true (max_lt (hb x).2 (hb y).2) hxy
    · rename_i hxy
      exact iff_of_false (lt_irrefl t) hxy
  · intro δ hp
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < δ/(t/2) by positivity)
    rw [lt_div_iff₀ (by positivity)] at hn
    let f (y : Y) : W := (z,n,y)
    refine ⟨f,fun _ _ h => congrArg (fun w : W => w.2.2) h,?_⟩
    intro y w ne
    change t-δ ≤ d (f y) w
    have hf : t-δ ≤ h (f y) := by
      change t-δ ≤ t - t/2 * (1/((n : ℝ)+1))
      linarith
    unfold d
    rw [if_neg (Ne.symm ne)]
    split
    · exact hf.trans (le_max_left _ _)
    · linarith

/-- Separate the blocks by a plus the distance of their base coordinates.
Different blocks may share a coordinate. -/
lemma blocks {I W : Type} [MetricSpace W] (b : I → K) (t a : ℝ)
    (ht : 0 < t) (ha : t ≤ a)
    (cap : ∀ u v : W, dist u v ≤ t) (sep : ∀ u v : W, u ≠ v → t/2 ≤ dist u v) :
    ∃ _ : MetricSpace (I × W), CompleteSpace (I × W) ∧
      (∀ i : I, ∀ u v : W, dist (i,u) (i,v) = dist u v) ∧
      (∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = a + dist (b i) (b j)) := by
  classical
  let d (x y : I × W) := if x.1 = y.1 then dist x.2 y.2 else a + dist (b x.1) (b y.1)
  have ds (x y) (hne : x ≠ y) : t/2 ≤ d x y := by
    unfold d
    split
    · rename_i he
      exact sep _ _ fun h => hne (Prod.ext he h)
    · linarith [dist_nonneg (x := b x.1) (y := b y.1)]
  have tri (x y z) : d x z ≤ d x y + d y z := by
    have dxy := dist_nonneg (x := x.2) (y := y.2)
    have dyz := dist_nonneg (x := y.2) (y := z.2)
    have bxy := dist_nonneg (x := b x.1) (y := b y.1)
    have byz := dist_nonneg (x := b y.1) (y := b z.1)
    unfold d
    by_cases h : x.1 = y.1
    · by_cases g : y.1 = z.1
      · simpa only [h,g,if_true] using dist_triangle x.2 y.2 z.2
      · simp only [h,if_true,if_neg g]; linarith
    by_cases g : y.1 = z.1
    · simp only [← g,if_true,if_neg h]; linarith
    rw [if_neg h, if_neg g]
    split
    · linarith [cap x.2 z.2]
    · linarith [dist_triangle (b x.1) (b y.1) (b z.1)]
  let mZ : MetricSpace (I × W) := {
    dist := d
    dist_self := fun x => by simp [d]
    dist_comm := fun x y => by
      simp only [d,@eq_comm _ x.1 y.1, dist_comm x.2 y.2, dist_comm (b x.1) (b y.1)]
    dist_triangle := tri
    eq_of_dist_eq_zero := fun {x y} e => by
      by_contra ne
      linarith [ds x y ne] }
  refine ⟨mZ,uniformlyDiscrete (s := t/2) (by positivity) ds,?_,?_⟩
  · exact fun _ _ _ => if_pos rfl
  · exact fun _ _ _ _ ne => if_neg ne

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

set_option maxHeartbeats 900000 in

/-- Optimize at the level of coordinates before deciding how many blocks
are needed. Equality of coordinates is an open condition at an isolated
point. This is the reason for the last, stronger bound only there. -/
lemma bestList [CompactSpace X] [CompactSpace K] (x : ℕ → X) (k : ℕ → K)
    (t a : ℝ) (ht : 0 < t) (ha : t ≤ a) :
    ∃ (e : ℝ) (f : ℕ ⊕ ℕ → X) (g : ℕ ⊕ ℕ → K),
    (∀ n, f (.inl n) = x n) ∧ (∀ n, g (.inr n) = k n) ∧
    t ≤ e ∧ (Infinite K → a ≤ e) ∧
    (∀ i j, dist (f i) (f j) ≤ e + a + dist (g i) (g j)) ∧
    (∀ i j, g i ≠ g j → a + dist (g i) (g j) ≤ e + dist (f i) (f j)) ∧
    (∀ i j, g i = g j → IsOpen {g i} → dist (f i) (f j) ≤ e + t) ∧
    ∀ (d : ℝ) (u : ℕ ⊕ ℕ → X) (v : ℕ ⊕ ℕ → K),
      (∀ n, u (.inl n) = x n) → (∀ n, v (.inr n) = k n) →
      t ≤ d → (Infinite K → a ≤ d) →
      (∀ i j, dist (u i) (u j) ≤ d + a + dist (v i) (v j)) →
      (∀ i j, v i ≠ v j → a + dist (v i) (v j) ≤ d + dist (u i) (u j)) →
      (∀ i j, v i = v j → IsOpen {v i} → dist (u i) (u j) ≤ d + t) →
      e ≤ d := by
  classical
  let I := ℕ ⊕ ℕ
  let A := ℝ × (I → X) × (I → K)
  let b (p : A) := p.1
  let F (p : A) := p.2.1
  let G (p : A) := p.2.2
  have cb : Continuous b := continuous_fst
  have cf (i : I) : Continuous (fun p => F p i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have cg (i : I) : Continuous (fun p => G p i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  let S : Set A := {p |
    (∀ n, F p (.inl n) = x n) ∧ (∀ n, G p (.inr n) = k n) ∧
    (Infinite K → a ≤ b p) ∧
    (∀ i j, dist (F p i) (F p j) ≤ b p + a + dist (G p i) (G p j)) ∧
    (∀ i j, G p i ≠ G p j → a + dist (G p i) (G p j) ≤ b p + dist (F p i) (F p j)) ∧
    ∀ i j l, IsOpen {l} → G p i = l → G p j = l →
      dist (F p i) (F p j) ≤ b p + t}
  have closed : IsClosed S := by
    unfold S
    simp only [ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))))
    · rw [ofPred_forall]
      exact isClosed_iInter fun n => isClosed_eq (cf _) continuous_const
    · rw [ofPred_forall]
      exact isClosed_iInter fun n => isClosed_eq (cg _) continuous_const
    · exact isClosed_imp isOpen_const (isClosed_le continuous_const cb)
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((cf i).dist (cf j)) ((cb.add continuous_const).add ((cg i).dist (cg j)))
    · rw [ofPred_forall]
      apply isClosed_iInter
      intro i
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_imp (isOpen_ne_fun (cg i) (cg j))
        (isClosed_le (continuous_const.add ((cg i).dist (cg j))) (cb.add ((cf i).dist (cf j))))
    · rw [ofPred_forall]
      apply isClosed_iInter
      intro i
      rw [ofPred_forall]
      apply isClosed_iInter
      intro j
      rw [ofPred_forall]
      apply isClosed_iInter
      intro l
      by_cases hl : IsOpen ({l} : Set K)
      · simp only [hl, true_implies]
        exact isClosed_imp (hl.preimage (cg i)) (isClosed_imp (hl.preimage (cg j))
          (isClosed_le ((cf i).dist (cf j)) (cb.add continuous_const)))
      · simp [hl]
  obtain ⟨B,hB⟩ := Metric.isBounded_iff.mp
    (isBounded_of_compactSpace : Bornology.IsBounded (univ : Set X))
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp
    (isBounded_of_compactSpace : Bornology.IsBounded (univ : Set K))
  have bx (u v : X) : dist u v ≤ B := hB (mem_univ u) (mem_univ v)
  have bk (u v : K) : dist u v ≤ C := hC (mem_univ u) (mem_univ v)
  let L := max B (a+C)
  have bl : B ≤ L := le_max_left _ _
  have cl : a + C ≤ L := le_max_right _ _
  have al : a ≤ L := by linarith [bk (k 0) (k 0),dist_self (k 0)]
  let U : Set A := Icc t L ×ˢ univ
  have hU : IsCompact U := isCompact_Icc.prod isCompact_univ
  have ne : (U ∩ S).Nonempty := by
    let u : I → X := Sum.elim x (fun _ => x 0)
    let v : I → K := Sum.elim (fun _ => k 0) k
    refine ⟨(L,u,v),⟨⟨ha.trans al, le_rfl⟩,mem_univ _⟩,fun _ => rfl,fun _ => rfl,
      fun _ => al,?_,?_,?_⟩
    · intro i j
      change dist (u i) (u j) ≤ L + a + dist (v i) (v j)
      linarith [bx (u i) (u j), dist_nonneg (x := v i) (y := v j)]
    · intro i j _
      change a + dist (v i) (v j) ≤ L + dist (u i) (u j)
      linarith [bk (v i) (v j), dist_nonneg (x := u i) (y := u j)]
    · intro i j l _ _ _
      change dist (u i) (u j) ≤ L + t
      linarith [bx (u i) (u j)]
  obtain ⟨p,⟨hp,hx,hk,hi,h1,h2,h3⟩,mini⟩ :=
    (hU.inter_right closed).exists_isMinOn ne cb.continuousOn
  refine ⟨b p,F p,G p,hx,hk,hp.1.1,hi,h1,h2,
    fun i j e h => h3 i j _ h rfl e.symm,?_⟩
  intro d u v ux vk hd di d1 d2 d3
  by_cases dl : d ≤ L
  · have mem : (d,u,v) ∈ U ∩ S := by
      refine ⟨⟨⟨hd,dl⟩,mem_univ _⟩,ux,vk,di,d1,d2,?_⟩
      intro i j l hl hi hj
      change v i = l at hi
      exact d3 i j (hi.trans hj.symm) (by rw [hi]; exact hl)
    exact mini mem
  · exact hp.1.2.trans (le_of_not_ge dl)

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

variable {I W : Type} [MetricSpace (I × W)]

set_option maxHeartbeats 800000 in

/-- Realize the optimum. On each block use the internal colors at an isolated
coordinate. At a limit coordinate use a whole block for each color. -/
lemma realizeList {A : Type} [Nonempty A] [Nonempty (I × W)]
    (t a e : ℝ) (ht : 0 < t) (te : t ≤ e) (ae : Infinite K → a ≤ e)
    (f : A → X) (g : A → K) (df : DenseRange f)
    (h1 : ∀ i j, dist (f i) (f j) ≤ e + a + dist (g i) (g j))
    (h2 : ∀ i j, g i ≠ g j → a + dist (g i) (g j) ≤ e + dist (f i) (f j))
    (h3 : ∀ i j, g i = g j → IsOpen {g i} → dist (f i) (f j) ≤ e + t)
    (b : I → K) (slots : I × W → ℕ) (c : X → ℕ)
    (close : ∀ x y, c x = c y → dist x y < t)
    (covers : ∀ i, ∃ z : I × W, b z.1 = g i ∧ slots z = c (f i))
    (inh : ∀ i, ∃ p, g p = b i)
    (cap : ∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = a + dist (b i) (b j))
    (unique : ∀ i j, b i = b j → IsOpen {b i} → i = j)
    (spread : ∀ i u v, slots (i,u) ≠ slots (i,v) →
      IsOpen {b i} ∧ dist (i,u) (i,v) = t) :
    ∃ E : CommonEmbedding X (I × W), separation E ≤ ENNReal.ofReal (e/2) := by
  classical
  let sel (k : K) : A := if h : ∃ i, g i = k then h.choose else Classical.choice ‹Nonempty A›
  let R (z : I × W) (p : A) := g p = b z.1 ∧
    (if ∃ i, g i = b z.1 ∧ c (f i) = slots z then c (f p) = slots z else p = sel (b z.1))
  have allX (p : A) : ∃ z, R z p := by
    obtain ⟨z,hz,hs⟩ := covers p
    have w : ∃ i, g i = b z.1 ∧ c (f i) = slots z := ⟨p,hz.symm,hs.symm⟩
    exact ⟨z,hz.symm,by rw [if_pos w]; exact hs.symm⟩
  have allZ (z : I × W) : ∃ p, R z p := by
    by_cases h : ∃ i, g i = b z.1 ∧ c (f i) = slots z
    · obtain ⟨p,hp,hc⟩ := h
      exact ⟨p,hp,by rw [if_pos (show ∃ i, g i = b z.1 ∧ c (f i) = slots z from ⟨p,hp,hc⟩)]; exact hc⟩
    · refine ⟨sel (b z.1),?_,by rw [if_neg h]⟩
      unfold sel
      rw [dif_pos (inh z.1)]
      exact (inh z.1).choose_spec
  have lower (i j : I) (u v : W) (p q : A)
      (hp : R (i,u) p) (hq : R (j,v) q) : dist (i,u) (j,v) ≤ dist (f p) (f q) + e := by
    by_cases hij : i = j
    · subst j
      linarith [cap i u v, dist_nonneg (x := f p) (y := f q)]
    rw [out i j u v hij]
    have a1 : g p = b i := hp.1
    have a2 : g q = b j := hq.1
    by_cases h : b i = b j
    · have inf : Infinite K := by
        by_contra! fin
        exact hij (unique i j h (isOpen_discrete _))
      rw [h,dist_self]
      linarith [ae inf,dist_nonneg (x := f p) (y := f q)]
    rw [← a1, ← a2, add_comm (dist (f p) (f q))]
    exact h2 p q (by rwa [a1,a2])
  have high (i j : I) (u v : W) (p q : A)
      (hp : R (i,u) p) (hq : R (j,v) q) : dist (f p) (f q) ≤ dist (i,u) (j,v) + e := by
    have a1 : g p = b i := hp.1
    have a2 : g q = b j := hq.1
    by_cases hij : i = j
    · subst j
      by_cases h : slots (i,u) = slots (i,v)
      · have hc : c (f p) = c (f q) := by
          have hp' := hp.2
          have hq' := hq.2
          rw [h] at hp'
          simp only at hp' hq'
          split at hp' <;> rename_i hex
          · rw [if_pos hex] at hq'
            exact hp'.trans hq'.symm
          · rw [if_neg hex] at hq'
            rw [hp',hq']
        linarith [close _ _ hc, dist_nonneg (x := (i,u)) (y := (i,v))]
      obtain ⟨op,eq⟩ := spread i u v h
      rw [eq,add_comm t]
      exact h3 p q (a1.trans a2.symm) (by rwa [a1])
    rw [out i j u v hij,← a1,← a2]
    linarith [h1 p q]
  let P := {s : (I × W) × A // R s.1 s.2}
  let l (s : P) := f s.val.2
  let r (s : P) := s.val.1
  have onto : Function.Surjective r := by
    intro z
    obtain ⟨p,hp⟩ := allZ z
    exact ⟨⟨(z,p),hp⟩,rfl⟩
  have dense : DenseRange l := by
    intro x
    apply closure_mono _ (df x)
    rintro _ ⟨p,rfl⟩
    obtain ⟨z,hz⟩ := allX p
    exact ⟨⟨(z,p),hz⟩,rfl⟩
  have np : Nonempty P := onto.nonempty
  apply upperDense l r dense onto (e/2) (by linarith)
  rintro ⟨⟨⟨i,u⟩,p⟩,hp⟩ ⟨⟨⟨j,v⟩,q⟩,hq⟩
  change |dist (f p) (f q) - dist (i,u) (j,v)| ≤ _
  apply abs_sub_le_iff.mpr
  constructor <;> linarith [high i j u v p q hp hq, lower i j u v p q hp hq]

/-- Any smaller ambient separation would give a cheaper assignment on the
original dense lists, even if the distances to the images have no minima. -/
lemma certifyList [CompactSpace X] [Nonempty I] [Nonempty W]
    (x : ℕ → X) (k : ℕ → K) (t a e : ℝ)
    (best : ∀ (d : ℝ) (u : ℕ ⊕ ℕ → X) (v : ℕ ⊕ ℕ → K),
      (∀ n, u (.inl n) = x n) → (∀ n, v (.inr n) = k n) →
      t ≤ d → (Infinite K → a ≤ d) →
      (∀ i j, dist (u i) (u j) ≤ d + a + dist (v i) (v j)) →
      (∀ i j, v i ≠ v j → a + dist (v i) (v j) ≤ d + dist (u i) (u j)) →
      (∀ i j, v i = v j → IsOpen {v i} → dist (u i) (u j) ≤ d + t) →
      e ≤ d)
    (ta : t ≤ a) (b : I → K) (db : DenseRange b) (hit : ∀ n, ∃ i, b i = k n)
    (cap : ∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = a + dist (b i) (b j))
    (unique : ∀ i j, b i = b j → IsOpen {b i} → i = j)
    (spread : ∀ d < t, ∃ z : ℕ → I × W, ∀ i j, i ≠ j → d ≤ dist (z i) (z j))
    (realized : ∃ E : CommonEmbedding X (I × W), separation E ≤ ENNReal.ofReal (e/2)) :
    AchievesDistance X (I × W) := by
  classical
  obtain ⟨E,hE⟩ := realized
  refine ⟨E,fun U => hE.trans ?_⟩
  let _ := U.metric
  by_contra! h
  have hu : (separation U).toReal < e/2 := ENNReal.toReal_lt_of_lt_ofReal h
  obtain ⟨r,ur,re⟩ := exists_between hu
  have hr : separation U < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (ne_of_lt (h.trans_le le_top))]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr ur
  have wt : t ≤ 2*r := packing U r t hr spread
  let w := Classical.choice ‹Nonempty W›
  have wa : Infinite K → a ≤ 2*r := by
    intro hk
    have hi : Infinite I := by
      by_contra! hfin
      have hfull : range b = univ :=
        (finite_range b).isClosed.closure_eq.symm.trans db.closure_range
      exact infinite_univ (α := K) (hfull ▸ finite_range b)
    let q := Infinite.natEmbedding I
    apply packing U r a hr
    intro d hd
    refine ⟨fun n => (q n,w),fun i j ne => ?_⟩
    rw [out _ _ _ _ (q.injective.ne ne)]
    linarith [dist_nonneg (x := b (q i)) (y := b (q j))]
  obtain ⟨L,R⟩ := near U r hr
  choose z hz using L
  choose y hy using R
  choose l hl using hit
  let u : ℕ ⊕ ℕ → X := Sum.elim x (fun n => y (l n,w))
  let p : ℕ ⊕ ℕ → I × W := Sum.elim (fun n => z (x n)) (fun n => (l n,w))
  let v (i) := b (p i).1
  have good (i) : dist (U.left (u i)) (U.right (p i)) < r := by
    cases i with
    | inl n => exact hz _
    | inr n => exact hy _
  have small (i j) (q : (p i).1 = (p j).1) : dist (p i) (p j) ≤ t := by
    change dist ((p i).1,(p i).2) ((p j).1,(p j).2) ≤ t
    rw [q]
    exact cap _ _ _
  have big (i j) (q : (p i).1 ≠ (p j).1) :
      dist (p i) (p j) = a + dist (v i) (v j) := out _ _ _ _ q
  have lower : e ≤ 2*r := by
    refine best (2*r) u v (fun _ => rfl) hl wt wa ?_ ?_ ?_
    · intro i j
      have c := (cross U r _ _ _ _ (good i) (good j)).1
      by_cases q : (p i).1 = (p j).1
      · linarith [small i j q,dist_nonneg (x := v i) (y := v j)]
      linarith [big i j q]
    · intro i j ne
      have q : (p i).1 ≠ (p j).1 := fun q => ne (congrArg b q)
      linarith [(cross U r _ _ _ _ (good i) (good j)).2,big i j q]
    · intro i j eq op
      linarith [(cross U r _ _ _ _ (good i) (good j)).1,small i j (unique _ _ eq op)]
  linarith

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

set_option maxHeartbeats 1500000 in

/-- Coordinates can be repeated infinitely often at a prescribed limit
point, or kept at finite multiplicity everywhere. Both spaces have an
optimal embedding with the given compact comparator. -/
lemma compactProbe (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type) [Infinite Y] [CompactSpace K] (k₀ : K) (many : Prop)
    (t a : ℝ) (ht : 0 < t) (ha : t ≤ a) :
    ∃ (I W : Type) (_ : Countable I) (_ : Nonempty I) (_ : Nonempty W)
      (b : I → K) (c : W → ℕ) (_ : MetricSpace (I × W)),
      CompleteSpace (I × W) ∧ AchievesDistance X (I × W) ∧ DenseRange b ∧
      (∀ i j, b i = b j → IsOpen {b i} → i = j) ∧
      (many → ¬ IsOpen {k₀} → {i | b i = k₀}.Infinite) ∧
      (¬ many → ∀ k, {i | b i = k}.Finite) ∧
      (range c).Finite ∧
      (∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t) ∧
      (∀ i : I, ∀ u v : W, c u = c v → dist (i,u) (i,v) < t) ∧
      (∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = a + dist (b i) (b j)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ν : Y → W, Function.Injective ν ∧
        ∀ i : I, ∀ y w, w ≠ ν y → t-δ ≤ dist (i,ν y) (i,w) := by
  classical
  have : Nonempty K := ⟨k₀⟩
  let x := TopologicalSpace.denseSeq X
  let k : ℕ → K := fun n => Nat.casesOn n k₀ (TopologicalSpace.denseSeq K)
  have dk : DenseRange k := by
    refine Dense.mono ?_ (TopologicalSpace.denseRange_denseSeq K)
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,rfl⟩
  obtain ⟨e,f,g,fx,gk,te,ae,h1,h2,h3,mini⟩ := bestList x k t a ht ha
  have df : DenseRange f := by
    refine Dense.mono ?_ (TopologicalSpace.denseRange_denseSeq X)
    rintro _ ⟨n,rfl⟩
    exact ⟨.inl n,fx n⟩
  obtain ⟨m,mp,col,hcol,close⟩ := colors X t ht
  obtain ⟨W,nw,mw,c,hc,sc,cap,sep,gap,layer⟩ := makeBlock Y m mp t ht
  let I := {z : (range g) × ℕ // z.2 = 0 ∨
    (¬ IsOpen {z.1.val} ∧ (many ∨ z.2 < m))}
  let base (p : ℕ ⊕ ℕ) : I := ⟨(⟨g p,mem_range_self p⟩,0),Or.inl rfl⟩
  let b (i : I) := i.val.1.val
  let ix (i : I) := i.val.2
  have nb : Nonempty I := ⟨base (.inr 0)⟩
  have : Countable (range g) := (countable_range _).to_subtype
  have ci : Countable I := by unfold I; infer_instance
  have extI (i j : I) (h : b i = b j) (eq : ix i = ix j) : i = j :=
    Subtype.ext (Prod.ext (Subtype.ext h) eq)
  have iso (i : I) (op : IsOpen {b i}) : ix i = 0 :=
    i.property.resolve_right fun bad => bad.1 op
  have unique (i j) (h : b i = b j) (op : IsOpen {b i}) : i = j :=
    extI i j h ((iso i op).trans (iso j (by rwa [← h])).symm)
  have hit (n) : ∃ i, b i = k n := ⟨base (.inr n),gk n⟩
  have db : DenseRange b := by
    refine Dense.mono ?_ dk
    rintro _ ⟨n,rfl⟩
    exact hit n
  obtain ⟨mz,cz,inside,out⟩ := blocks b t a ht ha cap sep
  let _ : PseudoMetricSpace (I × W) := mz.toPseudoMetricSpace
  have icap (i : I) (u v : W) : dist (i,u) (i,v) ≤ t :=
    (inside i u v).trans_le (cap u v)
  have thick (δ : ℝ) (dp : 0 < δ) :
      ∃ ν : Y → W, Function.Injective ν ∧
        ∀ i : I, ∀ y w, w ≠ ν y → t-δ ≤ dist (i,ν y) (i,w) := by
    obtain ⟨ν,inj,hν⟩ := layer δ dp
    exact ⟨ν,inj,fun i y w ne => by rw [inside]; exact hν y w ne⟩
  refine ⟨I,W,ci,nb,nw,b,c,mz,cz,?_,db,unique,?_,?_,
    (finite_Iio m).subset (range_subset_iff.mpr hc),icap,?_,out,thick⟩
  · let slot (z : I × W) := if IsOpen {b z.1} then c z.2 else ix z.1
    have covers (p) : ∃ z : I × W, b z.1 = g p ∧ slot z = col (f p) := by
      by_cases op : IsOpen {g p}
      · obtain ⟨w,hw⟩ := sc _ (hcol (f p))
        refine ⟨(base p,w),rfl,?_⟩
        change (if IsOpen {g p} then c w else _) = _
        rwa [if_pos op]
      · let j : I := ⟨(⟨g p,mem_range_self p⟩,col (f p)),Or.inr ⟨op,Or.inr (hcol _)⟩⟩
        refine ⟨(j,Classical.choice nw),rfl,?_⟩
        change (if IsOpen {g p} then _ else col (f p)) = _
        rw [if_neg op]
    have different (i : I) (u v : W) (h : slot (i,u) ≠ slot (i,v)) :
        IsOpen {b i} ∧ dist (i,u) (i,v) = t := by
      by_cases op : IsOpen {b i}
      · have ne : c u ≠ c v := by simpa [slot,op] using h
        rw [inside]
        exact ⟨op,le_antisymm (cap u v) (not_lt.mp (mt (gap u v).mp ne))⟩
      simp [slot,op] at h
    have upper := realizeList t a e ht te ae f g df h1 h2 h3 b slot col close covers
      (fun i => i.val.1.property) icap out unique different
    apply certifyList x k t a e mini ha b db hit icap out unique _ upper
    intro d hd
    obtain ⟨ν,inj,hν⟩ := thick (t-d) (by linarith)
    let s := Infinite.natEmbedding Y
    let i := base (.inr 0)
    refine ⟨fun n => (i,ν (s n)), fun l r ne => ?_⟩
    have h := hν i (s l) (ν (s r)) (inj.ne (s.injective.ne ne.symm))
    rwa [sub_sub_cancel] at h
  · intro yes lim
    let j (n : ℕ) : I := ⟨(⟨k₀,⟨.inr 0,gk 0⟩⟩,n),Or.inr ⟨lim, Or.inl yes⟩⟩
    exact infinite_of_injective_forall_mem (f := j) (fun _ _ h => congrArg ix h) (fun _ => rfl)
  · intro no u
    refine Set.Finite.of_injOn (f := ix) ?_ ?_ (finite_Iio m)
    · intro i hi
      rcases i.property with z | ⟨_,h⟩
      · change i.val.2 < m
        rwa [z]
      exact h.resolve_left no
    · exact fun i hi j hj => extI i j ((show b i = u from hi).trans (show b j = u from hj).symm)
  · intro i u v eq
    rw [inside]
    exact (gap u v).mpr eq

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

variable {I W : Type} [Nonempty W] [MetricSpace (I × W)]

/-- A fixed positive gap between the distortion and the cost of crossing
blocks makes the coarse labels persistent at every finer precision. -/
lemma blockLabels (b : I → K) (s t r₀ : ℝ)
    (small : t < 2*r₀) (gap : 2*r₀ < s+t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = s+t + dist (b i) (b j))
    (E : CommonEmbedding Y (I × W)) (best : ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r) :
    letI := E.metric
    ∃ (l : Y → I) (w : Y → W), Function.Surjective l ∧
      (∀ x, dist (E.left x) (E.right (l x,w x)) < r₀) ∧
      (∀ x y, l x ≠ l y → s + dist (b (l x)) (b (l y)) ≤ dist x y) := by
  let _ := E.metric
  choose z hz using (near E r₀ (best r₀ small)).1
  let l := fun y => (z y).1
  let w := fun y => (z y).2
  have fixed (x : Y) (v : I × W) (hv : dist (E.left x) (E.right v) < r₀) : l x = v.1 := by
    by_contra ne
    have h := (cross E _ _ _ _ _ (hz x) hv).2
    rw [dist_self, out _ _ _ _ ne] at h
    linarith [dist_nonneg (x := b (l x)) (y := b v.1)]
  refine ⟨l,w,?_,hz,?_⟩
  · intro i
    obtain ⟨u⟩ := ‹Nonempty W›
    obtain ⟨x,hx⟩ := (near E _ (best _ small)).2 (i,u)
    exact ⟨x,fixed x (i,u) hx⟩
  intro x y ne
  by_contra! fail
  obtain ⟨r,lo,hi⟩ := exists_between
    (show t/2 < min r₀ ((s+t + dist (b (l x)) (b (l y)) - dist x y)/2) by
      apply lt_min <;> linarith)
  obtain ⟨lr,rr⟩ := lt_min_iff.mp hi
  have n := (near E r (best r (by linarith))).1
  obtain ⟨⟨i,u⟩,hu⟩ := n x
  obtain ⟨⟨j,v⟩,hv⟩ := n y
  have ei : l x = i := fixed x (i,u) (hu.trans lr)
  have ej : l y = j := fixed y (j,v) (hv.trans lr)
  subst i; subst j
  have h := (cross E _ _ _ _ _ hu hv).2
  rw [out _ _ _ _ ne] at h
  linarith

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

variable {I W : Type} [MetricSpace (I × W)]

/-- A lower bound into the block space automatically holds for the
greatest ultrapseudometric dominated by the original metric. -/
lemma sharpen [IsUltrametricDist K] (ρ : Y → Y → ℝ) (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (s : ℝ) (hs : 0 < s) (l : Y → I) (b : I → K)
    (low : ∀ x y, l x ≠ l y → s + dist (b (l x)) (b (l y)) ≤ dist x y) :
    ∀ x y, l x ≠ l y → s + dist (b (l x)) (b (l y)) ≤ ρ x y := by
  classical
  let f (x y : Y) := if l x = l y then 0 else s + dist (b (l x)) (b (l y))
  have small (x y) : f x y ≤ dist x y := by
    dsimp only [f]
    split
    · exact dist_nonneg
    exact low _ _ (by assumption)
  have tri (x y z) : f x z ≤ max (f x y) (f y z) := by
    by_cases e : l x = l y
    · apply le_max_of_le_right
      simp [f,e]
    by_cases h : l y = l z
    · apply le_max_of_le_left
      simp [f,h]
    dsimp only [f]
    rw [if_neg e,if_neg h]
    by_cases k : l x = l z
    · rw [if_pos k]
      exact le_max_of_le_left (add_nonneg hs.le dist_nonneg)
    rw [if_neg k,max_add_add_left]
    exact add_le_add_right (IsUltrametricDist.dist_triangle_max _ _ _) _
  intro x y h
  simpa only [f,if_neg h] using dom f small tri x y

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

variable {I W : Type} [Nonempty W] [MetricSpace (I × W)]

/-- Every color within a block can serve only one open s-ball. For each
pair in that color we may refine the precision by a different amount. -/
lemma cloudLabels (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (b : I → K) (c : W → ℕ) (s t : ℝ)
    (ht : 0 < t) (hs : s = 2*t)
    (inside : ∀ i : I, ∀ u v : W, c u = c v → dist (i,u) (i,v) < t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = s+t + dist (b i) (b j))
    (E : CommonEmbedding Y (I × W)) (best : ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r) :
    ∃ (l : Y → I) (w : Y → W),
      (∀ x y, l x ≠ l y → s + dist (b (l x)) (b (l y)) ≤ dist x y) ∧
      ∀ x y, l x = l y → c (w x) = c (w y) → ρ x y < s := by
  let _ := E.metric
  let r₀ := (s+t)/4
  have small : t < 2*r₀ := by dsimp [r₀]; linarith
  have tiny : 2*r₀ < s := by dsimp [r₀]; linarith
  obtain ⟨l,w,_,hw,low⟩ := blockLabels b s t r₀ small (by linarith) out E best
  refine ⟨l,w,low,?_⟩
  intro x y same color
  let z (u : Y) := (l u,w u)
  have close : dist (z x) (z y) < t := by
    dsimp only [z]; rw [same]
    exact inside _ _ _ color
  obtain ⟨r,lo,hi⟩ := exists_between (show t/2 < min r₀ ((s-dist (z x) (z y))/2) by
    apply lt_min <;> linarith)
  obtain ⟨lr,rr⟩ := lt_min_iff.mp hi
  choose u hu using (near E r (best r (by linarith))).2
  have link (a : Y) : dist a (u (z a)) < s := by
    have h := (cross E r₀ _ _ (z a) (z a) (hw a) ((hu _).trans lr)).1
    rw [dist_self] at h
    linarith
  have mid : dist (u (z x)) (u (z y)) < s := by
    linarith [(cross E r _ _ _ _ (hu (z x)) (hu (z y))).1]
  apply (tri x (u (z x)) y).trans_lt
  refine max_lt ((weak _ _).trans_lt (link x)) ((tri _ (u (z y)) _).trans_lt ?_)
  exact max_lt ((weak _ _).trans_lt mid) ((weak _ _).trans_lt (by rw [dist_comm]; exact link y))

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

variable {A B : Type}

/-- Finite quotients at strictly positive resolution. -/
lemma partitionAt [CompactSpace K] [IsUltrametricDist K] (ε : ℝ) (hp : 0 < ε) :
    ∃ (J : Type) (_ : Finite J) (π : K → J), Function.Surjective π ∧
      (∀ j, IsOpen {x | π x = j}) ∧
      ∀ x y, π x = π y ↔ dist x y < ε := by
  let p (x : K) := ball x ε
  obtain ⟨s,_,fs,cover⟩ := isCompact_univ.finite_cover_balls (X := K) hp
  have fin : (range p).Finite := by
    apply (fs.image p).subset
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨y,hy,IsUltrametricDist.ball_eq_of_mem hxy⟩
  let π (x : K) : range p := ⟨p x, mem_range_self x⟩
  have sur : Function.Surjective π := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have eq (x y : K) : π x = π y ↔ dist x y < ε := by
    constructor
    · intro h
      have q : ball x ε = ball y ε := congrArg Subtype.val h
      exact mem_ball.mp (q ▸ mem_ball_self (x := x) hp : x ∈ ball y ε)
    · intro h
      exact Subtype.ext (IsUltrametricDist.ball_eq_of_mem (mem_ball.mpr h)).symm
  refine ⟨range p,fin.to_subtype,π,sur,?_,eq⟩
  intro j
  obtain ⟨y,rfl⟩ := sur j
  simp_rw [eq]
  exact isOpen_ball

lemma denseHits {p : A → K} (dp : DenseRange p) {J : Type} (π : K → J)
    (sπ : Function.Surjective π) (op : ∀ j, IsOpen {x | π x = j}) :
    Function.Surjective (π ∘ p) := by
  intro j
  obtain ⟨u,hu⟩ := sπ j
  exact dp.exists_mem_open (op j) ⟨u,hu⟩

/-- Dense input and output give a permutation at every finite resolution.
In particular no distinct input coordinates can coalesce. -/
lemma noMerge [CompactSpace K] [IsUltrametricDist K] {p q : A → K}
    (dp : DenseRange p) (dq : DenseRange q)
    (short : ∀ x y, dist (q x) (q y) ≤ dist (p x) (p y)) (x y : A)
    (same : q x = q y) : p x = p y := by
  classical
  by_contra ne
  let ε := dist (p x) (p y)
  have pos : 0 < ε := dist_pos.mpr ne
  obtain ⟨J,fj,π,sπ,op,eq⟩ := partitionAt (K := K) ε pos
  choose u hu using denseHits dp π sπ op
  let r (j : J) := π (q (u j))
  have hr (z) : r (π (p z)) = π (q z) :=
    (eq _ _).mpr ((short _ _).trans_lt ((eq _ _).mp (hu (π (p z)))))
  have onto : Function.Surjective r := by
    intro j
    obtain ⟨z,hz⟩ := denseHits dq π sπ op j
    exact ⟨_,(hr z).trans hz⟩
  have h := Finite.injective_iff_surjective.mpr onto
  have ee := h ((hr x).trans ((congrArg π same).trans (hr y).symm))
  exact lt_irrefl ε ((eq _ _).mp ee)

lemma isolatedOnFinite {s : Set K} (op : IsOpen s) (fin : s.Finite) {x : K} (hx : x ∈ s) :
    IsOpen {x} := by
  have eq : s \ (s \ {x}) = {x} := by
    ext y
    simp only [Set.mem_sdiff,mem_singleton_iff]
    by_cases e : y = x
    · simp [e,hx]
    tauto
  rw [← eq]
  exact op.sdiff (fin.sdiff.isClosed)

lemma infinitelyMany {s : Set K} (op : IsOpen s) (inf : s.Infinite)
    {p : A → K} (dp : DenseRange p) : Infinite {x | p x ∈ s} := by
  by_contra! fin
  have fs : (p ⁻¹' s).Finite := Set.finite_coe_iff.mp fin
  apply inf
  apply (fs.image p).subset
  intro z hz
  have h : z ∈ closure (s ∩ range p) := op.inter_closure ⟨hz,dp z⟩
  have h' : s ∩ range p ⊆ p '' (p ⁻¹' s) := by
    rintro _ ⟨hx,a,rfl⟩
    exact ⟨a,hx,rfl⟩
  exact closure_minimal h' (fs.image p).isClosed h

/-- Match indices over a nonempty open piece. On a finite piece every point
is isolated, so both labelings have multiplicity one. -/
lemma matchPiece [Countable B] {p : A → K} {q : B → K}
    (dp : DenseRange p) (dq : DenseRange q)
    (ip : ∀ i j, p i = p j → IsOpen {p i} → i = j)
    (iq : ∀ i j, q i = q j → IsOpen {q i} → i = j)
    (s : Set K) (op : IsOpen s) (_ne : s.Nonempty) :
    ∃ f : {x // p x ∈ s} → {y // q y ∈ s}, Function.Surjective f ∧
       (Countable A → Function.Injective f) := by
  classical
  let U := {x // p x ∈ s}
  let V := {y // q y ∈ s}
  rcases s.finite_or_infinite with small | big
  · have iso (k : s) : IsOpen {k.val} := isolatedOnFinite op small k.property
    have bij {C : Type} (r : C → K) (dr : DenseRange r)
        (ir : ∀ i j, r i = r j → IsOpen {r i} → i = j) :
        Function.Bijective (fun x : {z // r z ∈ s} => (⟨r x.val,x.property⟩ : s)) := by
      constructor
      · intro x y h
        exact Subtype.ext (ir _ _ (congrArg Subtype.val h) (iso ⟨_,x.property⟩))
      · intro k
        obtain ⟨z,hz⟩ := dr.exists_mem_open (iso k) (singleton_nonempty _)
        have he : r z = k.val := hz
        exact ⟨⟨z,by rw [he]; exact k.property⟩,Subtype.ext he⟩
    let e := (Equiv.ofBijective _ (bij p dp ip)).trans (Equiv.ofBijective _ (bij q dq iq)).symm
    exact ⟨e,e.surjective,fun _ => e.injective⟩
  have ua : Infinite U := infinitelyMany op big dp
  have vb : Infinite V := infinitelyMany op big dq
  by_cases ca : Countable A
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := U) (β := V)
    exact ⟨e,e.surjective,fun _ => e.injective⟩
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat V
  let embed := Infinite.natEmbedding U
  have h := embed.injective.comp hg
  exact ⟨Function.invFun (embed ∘ g), (Function.leftInverse_invFun h).surjective,
    fun hh => (ca hh).elim⟩

lemma matchDense [CompactSpace K] [IsUltrametricDist K] [Countable B]
    {p : A → K} {q : B → K} (dp : DenseRange p) (dq : DenseRange q)
    (ip : ∀ i j, p i = p j → IsOpen {p i} → i = j)
    (iq : ∀ i j, q i = q j → IsOpen {q i} → i = j)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ f : A → B, Function.Surjective f ∧ (Countable A → Function.Injective f) ∧
      ∀ x, dist (p x) (q (f x)) < ε := by
  classical
  obtain ⟨J,_,π,sπ,op,eq⟩ := partitionAt (K := K) ε hp
  have hit (j) : {x | π x = j}.Nonempty := sπ j
  choose h sh ih using fun j => matchPiece dp dq ip iq _ (op j) (hit j)
  let f (x : A) : B := (h (π (p x)) ⟨x,rfl⟩).val
  have direct (x : A) (j : J) (e : π (p x) = j) : f x = (h j ⟨x,e⟩).val := by
    subst j; rfl
  have preserves (x : A) : π (q (f x)) = π (p x) := (h _ ⟨x,rfl⟩).property
  refine ⟨f,?_,?_,fun x => (eq _ _).mp (preserves x).symm⟩
  · intro y
    obtain ⟨⟨x,hx⟩,e⟩ := sh (π (q y)) ⟨y,rfl⟩
    exact ⟨x,(direct x _ hx).trans (congrArg Subtype.val e)⟩
  · intro ca x y e
    have d : π (p x) = π (p y) := by rw [← preserves x, ← preserves y,e]
    have u := (direct x _ d).symm.trans e
    have v := ih (π (p y)) ca (Subtype.ext (show (h _ ⟨x,d⟩).val = (h _ ⟨y,rfl⟩).val from u))
    exact congrArg Subtype.val v

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

variable {I W : Type} [MetricSpace (I × W)]

lemma coordinateError (p : Y → K) (b : I → K) (s t δ : ℝ) (st : s ≤ 2*t)
    (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = s+t + dist (b i) (b j))
    (x y : Y) (i j : I) (u v : W) (ne : i ≠ j) (diff : p x ≠ p y)
    (dx : dist (p x) (b i) < δ/2) (dy : dist (p y) (b j) < δ/2) :
    |dist x y - dist (i,u) (j,v)| ≤ t+δ := by
  have pos := dist_pos.mpr diff
  have h := eq x y
  have e : dist (p x) (p y) = ρ x y - s := by
    rw [h] at pos
    exact h.trans (max_eq_left (by grind))
  have sxy : s < dist x y := by linarith [weak x y]
  have hi := (bdry x y sxy).2
  have lo := weak x y
  have l := dist_triangle4 (p x) (b i) (b j) (p y)
  have r := dist_triangle4 (b i) (p x) (p y) (b j)
  rw [dist_comm (b j) (p y)] at l
  rw [dist_comm (b i) (p x)] at r
  rw [out _ _ _ _ ne, abs_le]
  constructor <;> linarith

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace K]

variable {I W : Type} [MetricSpace (I × W)]

lemma ontoBlocks [CompactSpace K] [IsUltrametricDist K] [Countable I] (p : Y → K) (b : I → K)
    (dp : DenseRange p) (db : DenseRange b)
    (iso : ∀ i j, b i = b j → IsOpen {b i} → i = j)
    (δ : ℝ) (dpos : 0 < δ) :
    ∃ l : Y → I, Function.Surjective l ∧ (∀ x y, p x = p y → l x = l y) ∧
      (Countable (range p) → ∀ x y, l x = l y → p x = p y) ∧
      ∀ x, dist (p x) (b (l x)) < δ/2 := by
  have dr : DenseRange (Subtype.val : range p → K) := by
    refine Dense.mono ?_ dp
    rintro _ ⟨x,rfl⟩
    exact ⟨rangeFactorization p x,rfl⟩
  obtain ⟨f,sf,hf,df⟩ := matchDense dr db (fun _ _ e _ => Subtype.ext e) iso
    (δ/2) (by positivity)
  exact ⟨f ∘ rangeFactorization p,sf.comp rangeFactorization_surjective,
    fun _ _ e => congrArg f (Subtype.ext e),
    fun co _ _ e => congrArg Subtype.val (hf co e), fun x => df (rangeFactorization p x)⟩

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

variable {I W : Type} [MetricSpace (I × W)]

variable [Nonempty I] [Nonempty W]

/-- The large-distortion test uses entire blocks. -/
lemma wide [Nonempty Y] [CompactSpace K] [IsUltrametricDist K] [Countable I]
    (p : Y → K) (b : I → K) (s t : ℝ) (ht : 0 < t) (st : s ≤ 2*t)
    (dp : DenseRange p) (db : DenseRange b)
    (iso : ∀ i j, b i = b j → IsOpen {b i} → i = j)
    (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s)
    (bd : ∀ x y : Y, dist x y ≤ t)
    (cap : ∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = s+t + dist (b i) (b j))
    (att : AchievesDistance Y (I × W)) :
    ∃ e : CommonEmbedding Y (I × W), ∀ r : ℝ, t < 2*r → separation e < ENNReal.ofReal r := by
  apply optimalLimit t ht _ att
  intro δ hd
  obtain ⟨l,sl,hl,_,dl⟩ := ontoBlocks p b dp db iso δ hd
  let g := fun z : Y × W => (l z.1,z.2)
  refine ⟨Y × W,inferInstance,Prod.fst,g,?_,?_,?_⟩
  · intro y
    exact ⟨(y,Classical.arbitrary W),rfl⟩
  · rintro ⟨i,w⟩
    obtain ⟨x,rfl⟩ := sl i
    exact ⟨(x,w),rfl⟩
  rintro ⟨x,u⟩ ⟨y,v⟩
  dsimp only [g]
  by_cases h : l x = l y
  · rw [h, abs_le]
    constructor <;> linarith [bd x y, cap (l y) u v, dist_nonneg (x := x) (y := y),
      dist_nonneg (x := (l y,u)) (y := (l y,v))]
  exact coordinateError p b s t δ st ρ weak eq bdry out x y _ _ u v h (mt (hl x y) h) (dl x) (dl y)

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace K]

variable {I W : Type} [MetricSpace (I × W)]

/-- Reserve a high layer in each block. The rest of that block is sent
to a fixed representative. Different images force a high-layer endpoint. -/
lemma highLayer (l : Y → I) (sl : Function.Surjective l) (ν : Y → W)
    (inj : Function.Injective ν) (a : ℝ)
    (high : ∀ i : I, ∀ y w, w ≠ ν y → a ≤ dist (i,ν y) (i,w)) :
    ∃ f : I × W → Y, Function.Surjective f ∧ (∀ i w, l (f (i,w)) = i) ∧
      ∀ i u v, f (i,u) ≠ f (i,v) → a ≤ dist (i,u) (i,v) := by
  classical
  choose rep hrep using sl
  let q (x : Y) := (l x,ν x)
  have hq : Function.Injective q := fun _ _ e => inj (congrArg Prod.snd e)
  let f := Function.extend q id (fun z => rep z.1)
  have fq (x : Y) : f (q x) = x := hq.extend_apply _ _ _
  have alt (i : I) (w : W) : (l (f (i,w)) = i ∧ w = ν (f (i,w))) ∨ f (i,w) = rep i := by
    by_cases h : ∃ x, q x = (i,w)
    · obtain ⟨x,hx⟩ := h
      have h' : f (i,w) = x := hx ▸ fq x
      rw [h']
      exact Or.inl ⟨congrArg Prod.fst hx,(congrArg Prod.snd hx).symm⟩
    exact Or.inr (Function.extend_apply' _ _ _ h)
  refine ⟨f,fun x => ⟨q x,fq x⟩,?_,?_⟩
  · intro i w
    rcases alt i w with h|h
    · exact h.1
    rw [h,hrep]
  intro i u v ne
  have d : u ≠ v := fun e => ne (e ▸ rfl)
  rcases alt i u with ⟨_,eq⟩|e
  · have a' := high i (f (i,u)) v (by rwa [← eq,ne_comm])
    rwa [← eq] at a'
  rcases alt i v with ⟨_,eq⟩|e'
  · have a' := high i (f (i,v)) u (by rwa [← eq])
    rwa [← eq,dist_comm] at a'
  exact (ne (e.trans e'.symm)).elim

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

variable {I W : Type} [MetricSpace (I × W)]

variable [Nonempty I] [Nonempty W]

set_option maxHeartbeats 500000 in

lemma narrow [Nonempty Y] (p : Y → K) (b : I → K) (s t : ℝ) (ht : 0 < t) (hs : s = 2*t)
    (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s)
    (matchings : ∀ δ : ℝ, 0 < δ → ∃ l : Y → I, Function.Surjective l ∧
      (∀ x y, l x = l y ↔ p x = p y) ∧ ∀ x, dist (p x) (b (l x)) < δ/2)
    (cap : ∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = s+t + dist (b i) (b j))
    (thick : ∀ δ : ℝ, 0 < δ → ∃ ν : Y → W, Function.Injective ν ∧
        ∀ i : I, ∀ y w, w ≠ ν y → t-δ ≤ dist (i,ν y) (i,w))
    (att : AchievesDistance Y (I × W)) :
    ∃ e : CommonEmbedding Y (I × W), ∀ r : ℝ, t < 2*r → separation e < ENNReal.ofReal r := by
  apply optimalLimit t ht _ att
  intro δ hd
  obtain ⟨l,sl,hl,dl⟩ := matchings δ hd
  obtain ⟨ν,inj,high⟩ := thick δ hd
  obtain ⟨f,sf,lf,apart⟩ := highLayer l sl ν inj _ high
  refine ⟨I × W,inferInstance,f,id,sf,Function.surjective_id,?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩
  dsimp only [id]
  by_cases h : i = j
  · subst j
    have same := (hl _ _).mp ((lf i u).trans (lf i v).symm)
    have e := eq (f (i,u)) (f (i,v))
    rw [same,dist_self] at e
    have bd : dist (f (i,u)) (f (i,v)) ≤ s := by
      by_contra! h
      linarith [(max_le_iff.mp e.ge).1,(bdry _ _ h).1]
    rw [abs_le]
    constructor
    · linarith [dist_nonneg (x := f (i,u)) (y := f (i,v)),cap i u v]
    by_cases w : f (i,u) = f (i,v)
    · rw [w,dist_self]
      linarith [dist_nonneg (x := (i,u)) (y := (i,v))]
    linarith [apart i u v w]
  apply coordinateError p b s t δ hs.le ρ weak eq bdry out _ _ _ _ _ _ h
  · rw [Ne, ← hl,lf,lf]; exact h
  · simpa only [lf] using dl (f (i,u))
  simpa only [lf] using dl (f (j,v))

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

variable [CompactSpace X] [Nonempty X] [Infinite Y] [CompactSpace K] [IsUltrametricDist K]

set_option maxHeartbeats 600000 in

/-- When the compact coordinate space is infinite, infinitely many
repeated blocks at one limit coordinate demand an infinite packing
in a single fiber. The same test forces countability. -/
lemma manyBlocks [Infinite K] (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (p : Y → K) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (st : s ≤ 2*t) (bd : ∀ x y : Y, dist x y ≤ t)
    (dp : DenseRange p) (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s) :
    Countable (range p) ∧
      ∃ u : ℕ → Y, (∀ i, p (u i) = p (u 0)) ∧ ∀ i j, i ≠ j → s ≤ ρ (u i) (u j) := by
  classical
  have noniso : ∃ k₀ : K, ¬ IsOpen {k₀} := by
    by_contra! e
    have : DiscreteTopology K := discreteTopology_iff_isOpen_singleton.mpr e
    exact Infinite.not_finite (finite_of_compact_of_discrete (X := K))
  obtain ⟨k₀,hk⟩ := noniso
  obtain ⟨I,W,ci,ni,nw,b,c,mz,cz,ax,db,iso,big,_,_,cap,_,out,_⟩ :=
    compactProbe X Y k₀ True t (s+t) ht (by linarith)
  obtain ⟨E,best⟩ := wide p b s t ht st dp db iso ρ weak eq bdry bd cap out (transfer _ ax)
  obtain ⟨l,_,sl,_,low⟩ := blockLabels b s t ((t+s/2)/2)
    (by linarith) (by linarith) out E best
  have low' := sharpen ρ dom s hs l b low
  have dl : DenseRange (b ∘ l) := by
    change Dense (range (b ∘ l))
    rw [sl.range_comp]
    exact db
  have short (x y) : dist ((b ∘ l) x) ((b ∘ l) y) ≤ dist (p x) (p y) := by
    dsimp only [Function.comp]
    by_cases e : l x = l y
    · rw [e,dist_self]; exact dist_nonneg
    rw [eq]
    exact le_max_of_le_left (by linarith [low' x y e])
  have rigid := noMerge dp dl short
  choose v hv using sl
  constructor
  · have sur : Function.Surjective (fun i => rangeFactorization p (v i)) := by
      rintro ⟨_,x,rfl⟩
      exact ⟨l x,Subtype.ext (rigid _ _ (congrArg b (hv _)))⟩
    exact sur.countable
  let j := (big trivial hk).natEmbedding _
  let u (n : ℕ) := v (j n).val
  have ju (n : ℕ) : l (u n) = (j n).val := hv _
  have bu (n : ℕ) : (b ∘ l) (u n) = k₀ := by
    rw [Function.comp_apply,ju]
    exact (j n).property
  refine ⟨u,fun i => rigid _ _ ((bu i).trans (bu 0).symm),?_⟩
  intro i j' ne
  have e : l (u i) ≠ l (u j') := by
    rw [ju,ju]
    exact fun h => ne (j.injective (Subtype.ext h))
  exact le_trans (le_add_of_nonneg_right dist_nonneg) (low' _ _ e)

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z]

variable [CompactSpace X] [Nonempty X]

/-- If there are only finitely many coordinates then every infinite
packing has an infinite subpacking in a single fiber. -/
lemma finiteCoords [Finite K] (ρ : Y → Y → ℝ) (p : Y → K) (s : ℝ)
    (pack : ∃ u : ℕ → Y, ∀ i j, i ≠ j → s ≤ ρ (u i) (u j)) :
    Countable (range p) ∧
      ∃ u : ℕ → Y, (∀ i, p (u i) = p (u 0)) ∧ ∀ i j, i ≠ j → s ≤ ρ (u i) (u j) := by
  obtain ⟨v,hv⟩ := pack
  obtain ⟨k,hk⟩ := Finite.exists_infinite_fiber (p ∘ v)
  let j := Infinite.natEmbedding ((p ∘ v) ⁻¹' {k})
  have eq (n : ℕ) : p (v (j n).val) = k := (j n).property
  exact ⟨inferInstance,fun n => v (j n).val,fun i => (eq i).trans (eq 0).symm,
    fun i l ne => hv _ _ (fun e => ne (j.injective (Subtype.ext e)))⟩

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

variable [CompactSpace X] [Nonempty X] [Infinite Y] [CompactSpace K] [IsUltrametricDist K]

set_option maxHeartbeats 600000 in

/-- Test again at half the critical scale, with finite multiplicity at
each coordinate. This rules out the infinite packing just obtained. -/
lemma fewBlocks (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (p : Y → K) (s : ℝ) (hs : 0 < s)
    (dp : DenseRange p) (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s)
    (co : Countable (range p)) (u : ℕ → Y) (same : ∀ i, p (u i) = p (u 0))
    (sep : ∀ i j, i ≠ j → s ≤ ρ (u i) (u j)) : False := by
  classical
  let t := s/2
  have ht : 0 < t := half_pos hs
  have st : s = 2*t := by dsimp [t]; ring
  obtain ⟨I,W,ci,ni,nw,b,c,mz,cz,ax,db,iso,_,few,fc,cap,inside,out,thick⟩ :=
    compactProbe X Y (p (u 0)) False t (s+t) ht (by linarith)
  have matchings (δ : ℝ) (hd : 0 < δ) : ∃ l : Y → I, Function.Surjective l ∧
      (∀ x y, l x = l y ↔ p x = p y) ∧ ∀ x, dist (p x) (b (l x)) < δ/2 := by
    obtain ⟨l,sl,hl,il,dl⟩ := ontoBlocks p b dp db iso δ hd
    exact ⟨l,sl,fun x y => ⟨il co x y,hl x y⟩,dl⟩
  obtain ⟨E,best⟩ := narrow p b s t ht st ρ weak eq bdry matchings cap out thick (transfer _ ax)
  obtain ⟨l,w,low,close⟩ := cloudLabels ρ weak tri b c s t ht st inside out E best
  have low' := sharpen ρ dom s hs l b low
  let k := b (l (u 0))
  have fixb (n : ℕ) : b (l (u n)) = k := by
    by_contra h
    have ne : l (u n) ≠ l (u 0) := fun e => h (congrArg b e)
    have e := eq (u n) (u 0)
    rw [same n,dist_self] at e
    have pos : 0 < dist (b (l (u n))) (b (l (u 0))) := dist_pos.mpr h
    linarith [(max_le_iff.mp e.ge).1,low' _ _ ne]
  have fi : Finite {i // b i = k} := (few id k).to_subtype
  have fj : Finite (range c) := fc.to_subtype
  let label (n : ℕ) : {i // b i = k} × range c :=
    (⟨l (u n),fixb n⟩,rangeFactorization c (w (u n)))
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite label
  exact (sep i j ne).not_gt (close _ _ (congrArg (fun z => z.1.val) e)
    (congrArg (fun z => z.2.val) e))

lemma boundedContradiction (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (p : Y → K) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (st : s ≤ 2*t) (bd : ∀ x y : Y, dist x y ≤ t)
    (dp : DenseRange p) (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s)
    (pack : ∃ u : ℕ → Y, ∀ i j, i ≠ j → s ≤ ρ (u i) (u j)) : False := by
  have h : Countable (range p) ∧
      ∃ u : ℕ → Y, (∀ i, p (u i) = p (u 0)) ∧ ∀ i j, i ≠ j → s ≤ ρ (u i) (u j) := by
    rcases finite_or_infinite K with fin | inf
    · exact finiteCoords ρ p s pack
    exact manyBlocks transfer p s t hs ht st bd dp ρ weak dom eq bdry
  obtain ⟨co,u,same,sep⟩ := h
  exact fewBlocks transfer p s hs dp ρ weak tri dom eq bdry co u same sep

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

open GromovHausdorff in
lemma compactAttains [CompactSpace X] [Nonempty X] [CompactSpace Z] [Nonempty Z] :
    AchievesDistance X Z := by
  let E : CommonEmbedding X Z := ⟨OptimalGHCoupling X Z,inferInstance,optimalGHInjl X Z,
    optimalGHInjr X Z,isometry_optimalGHInjl X Z,isometry_optimalGHInjr X Z⟩
  have ne (e : CommonEmbedding X Z) : separation e ≠ ⊤ := by
    let _ := e.metric
    exact hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range e.left_isometry.continuous).isBounded
      (isCompact_range e.right_isometry.continuous).isBounded
  refine ⟨E,fun e => (ENNReal.toReal_le_toReal (ne E) (ne e)).mp ?_⟩
  let _ := e.metric
  exact hausdorffDist_optimal.trans_le (ghDist_le_hausdorffDist e.left_isometry e.right_isometry)

set_option maxHeartbeats 500000 in

/-- Attainment against finite equilateral spaces forces all limiting
finite partitions by a positive gap to exist at the gap. -/
lemma limitingPartition [CompactSpace X] [Nonempty X] [Nonempty Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (bd : ∀ x y : Y, dist x y ≤ t)
    (n : ℕ) [NeZero n]
    (approx : ∀ r : ℝ, 0 < r → r < s → ∃ l : Y → Fin n, Function.Surjective l ∧
      ∀ x y, l x ≠ l y → r ≤ dist x y) :
    ∃ l : Y → Fin n, Function.Surjective l ∧ ∀ x y, l x ≠ l y → s ≤ dist x y := by
  let b : Fin n → Unit := fun _ => ()
  obtain ⟨mz,cz,inside,out⟩ := blocks (W := Unit) b t (s+t) ht (by linarith)
    (by intro u v; rw [Subsingleton.elim u v,dist_self]; exact ht.le)
    (fun u v ne => (ne (Subsingleton.elim u v)).elim)
  let _ : PseudoMetricSpace (Fin n × Unit) := mz.toPseudoMetricSpace
  have att : AchievesDistance Y (Fin n × Unit) := transfer _ compactAttains
  have opt : ∃ E : CommonEmbedding Y (Fin n × Unit),
      ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r := by
    apply optimalLimit t ht _ att
    intro δ hd
    obtain ⟨r,lo,hi⟩ := exists_between (show max 0 (s-δ) < s by
      exact max_lt hs (by linarith))
    obtain ⟨l,sl,low⟩ := approx r ((le_max_left _ _).trans_lt lo) hi
    refine ⟨Y,inferInstance,id,fun x => (l x,()),Function.surjective_id,?_,?_⟩
    · rintro ⟨i,⟨⟩⟩
      obtain ⟨x,rfl⟩ := sl i
      exact ⟨x,rfl⟩
    intro x y
    dsimp only [id]
    by_cases e : l x = l y
    · rw [e,dist_self,sub_zero,abs_of_nonneg dist_nonneg]
      linarith [bd x y]
    rw [out _ _ _ _ e,show b (l x) = b (l y) from rfl,dist_self,abs_le]
    constructor <;> linarith [bd x y,low x y e,(max_lt_iff.mp lo).2]
  obtain ⟨E,best⟩ := opt
  obtain ⟨l,w,sl,_,low⟩ := blockLabels b s t ((t+s/2)/2)
    (by linarith) (by linarith) out E best
  exact ⟨l,sl,fun x y e => le_trans (le_add_of_nonneg_right dist_nonneg) (low _ _ e)⟩

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace K]

lemma ballNames (ρ : Y → Y → ℝ) (_pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z)) (r : ℝ) (hr : 0 < r) :
    ∃ (A : Type) (q : Y → A), Function.Surjective q ∧
      ∀ x y, q x = q y ↔ ρ x y < r := by
  let b (x : Y) := {z : Y | ρ x z < r}
  refine ⟨range b,rangeFactorization b,rangeFactorization_surjective,?_⟩
  intro x y
  constructor
  · intro e
    have h : b x = b y := congrArg Subtype.val e
    have hy : y ∈ b y := (self y).trans_lt hr
    exact show y ∈ b x by rwa [h]
  intro h
  apply Subtype.ext
  change b x = b y
  ext z
  exact ⟨fun e => (tri y x z).trans_lt (max_lt (by rwa [symm y x]) e),
    fun e => (tri x y z).trans_lt (max_lt h e)⟩

lemma approxLabels (ρ : Y → Y → ℝ) (pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z)) (r : ℝ) (hr : 0 < r)
    (no : ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r) (n : ℕ) [NeZero n] :
    ∃ l : Y → Fin n, Function.Surjective l ∧ ∀ x y, l x ≠ l y → r ≤ ρ x y := by
  obtain ⟨A,q,sq,eq⟩ := ballNames ρ pos self symm tri r hr
  have : Infinite A := by
    by_contra! fin
    choose v hv using sq
    exact no ⟨range v,Set.finite_range v,fun x => ⟨v (q x),mem_range_self _,
      (eq _ _).mp (hv _).symm⟩⟩
  let e := Infinite.natEmbedding A
  have inj : Function.Injective (e ∘ (Fin.val : Fin n → ℕ)) := e.injective.comp Fin.val_injective
  let g := Function.invFun (e ∘ (Fin.val : Fin n → ℕ))
  have sg : Function.Surjective g := (Function.leftInverse_invFun inj).surjective
  refine ⟨g ∘ q,sg.comp sq,?_⟩
  intro x y ne
  by_contra! close
  exact ne (congrArg g ((eq _ _).mpr close))

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

lemma criticalPacking [CompactSpace X] [Nonempty X] [Nonempty Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (ρ : Y → Y → ℝ) (pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z)) (weak : ∀ x y, ρ x y ≤ dist x y)
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (bd : ∀ x y : Y, dist x y ≤ t)
    (no : ∀ r : ℝ, 0 < r → r < s → ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r) :
    ∃ u : ℕ → Y, ∀ i j, i ≠ j → s ≤ ρ (u i) (u j) := by
  classical
  obtain ⟨A,q,sq,eq⟩ := ballNames ρ pos self symm tri s hs
  have inf : Infinite A := by
    by_contra! fin
    let _ := Fintype.ofFinite A
    let n := Fintype.card A + 1
    have nz : NeZero n := ⟨Nat.succ_ne_zero _⟩
    have approx (r : ℝ) (hr : 0 < r) (rs : r < s) :
        ∃ l : Y → Fin n, Function.Surjective l ∧ ∀ x y, l x ≠ l y → r ≤ dist x y := by
      obtain ⟨l,sl,hl⟩ := approxLabels ρ pos self symm tri r hr (no r hr rs) n
      exact ⟨l,sl,fun x y e => (hl x y e).trans (weak _ _)⟩
    obtain ⟨l,sl,low⟩ := limitingPartition transfer s t hs ht bd n approx
    have : IsUltrametricDist Unit := ⟨fun a b c => by cases a; cases b; cases c; simp⟩
    have h := sharpen ρ dom s hs l (fun _ => ()) (fun x y e => by
      simpa only [dist_self,add_zero] using low x y e)
    choose v hv using sl
    have inj : Function.Injective (q ∘ v) := by
      intro i j he
      by_contra ne
      have d : l (v i) ≠ l (v j) := by rwa [hv,hv]
      have le := h _ _ d
      rw [dist_self,add_zero] at le
      exact le.not_gt ((eq _ _).mp he)
    have wrong := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at wrong
    exact (Nat.not_succ_le_self _) wrong
  choose a ha using sq
  let e := Infinite.natEmbedding A
  refine ⟨a ∘ e,?_⟩
  intro i j ne
  by_contra! close
  have e' : q (a (e i)) = q (a (e j)) := (eq _ _).mpr close
  rw [ha,ha] at e'
  exact ne (e.injective e')

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- Allow the coordinate set to be incomplete and to identify points. -/
lemma completeCoordinates {A : Type} (d : A → A → ℝ) (pos : ∀ x y, 0 ≤ d x y)
    (self : ∀ x, d x x = 0) (symm : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ max (d x y) (d y z)) :
    ∃ (B : Type) (_ : MetricSpace B) (_ : CompleteSpace B) (_ : IsUltrametricDist B)
      (p : A → B), DenseRange p ∧ ∀ x y, dist (p x) (p y) = d x y := by
  let _ : PseudoMetricSpace A := {
    dist := d
    dist_self := self
    dist_comm := symm
    dist_triangle := fun x y z => (tri x y z).trans (max_le (le_add_of_nonneg_right (pos _ _))
      (le_add_of_nonneg_left (pos _ _))) }
  let B := UniformSpace.Completion A
  have ub : IsUltrametricDist B := by
    constructor
    intro x y z
    apply UniformSpace.Completion.induction_on₃
      (p := fun x y z : B => dist x z ≤ max (dist x y) (dist y z)) x y z
    · exact isClosed_le (by fun_prop) (by fun_prop)
    intro a b c
    change dist (↑a : UniformSpace.Completion A) ↑c ≤ max (dist (↑a : UniformSpace.Completion A) ↑b) (dist (↑b : UniformSpace.Completion A) ↑c)
    rw [UniformSpace.Completion.dist_eq,UniformSpace.Completion.dist_eq,UniformSpace.Completion.dist_eq]
    exact tri a b c
  exact ⟨B,inferInstance,inferInstance,ub,_,UniformSpace.Completion.denseRange_coe,
    UniformSpace.Completion.dist_eq⟩

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace K]

lemma compactCoordinates [CompleteSpace K] (p : Y → K) (s : ℝ)
    (dp : DenseRange p) (ρ : Y → Y → ℝ)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (above : ∀ ε : ℝ, 0 < ε → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < s+ε) :
    CompactSpace K := by
  have tb : TotallyBounded (range p) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε he
    obtain ⟨f,hf,h⟩ := above ε he
    refine ⟨p '' f,hf.image _,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,d⟩ := h x
    exact Set.mem_iUnion₂.mpr ⟨p y,mem_image_of_mem _ hy,mem_ball.mpr
      (by rw [eq]; exact max_lt (by linarith) he)⟩
  have c := tb.closure.isCompact_of_isClosed isClosed_closure
  rw [dp.closure_range] at c
  exact isCompact_univ_iff.mp c

lemma criticalScale [Nonempty Y] (ρ : Y → Y → ℝ)
    (nc : ¬ ∀ r : ℝ, 0 < r → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r)
    (t : ℝ) (ht : 0 < t) (bd : ∀ x y : Y, ρ x y ≤ t) :
    ∃ s : ℝ, 0 < s ∧
      (∀ ε : ℝ, 0 < ε → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < s+ε) ∧
      ∀ r : ℝ, 0 < r → r < s → ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r := by
  let U := {r : ℝ | 0 < r ∧ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r}
  let y := Classical.arbitrary Y
  have ne : U.Nonempty :=
    ⟨t+1,by positivity,{y},finite_singleton y,
      fun x => ⟨y,rfl,by linarith [bd x y]⟩⟩
  have bdd : BddBelow U := ⟨0,fun _ hr => hr.1.le⟩
  have up (r : ℝ) (hr : sInf U < r) : ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r := by
    obtain ⟨u,⟨_,f,hf,h⟩,hu⟩ := exists_lt_of_csInf_lt ne hr
    exact ⟨f,hf,fun x => by
      obtain ⟨z,hz,hx⟩ := h x
      exact ⟨z,hz,hx.trans hu⟩⟩
  refine ⟨sInf U,?_,fun ε h => up _ (by linarith),
    fun r hr e h => e.not_ge (csInf_le bdd (show r ∈ U from ⟨hr,h⟩))⟩
  by_contra! h
  exact nc (fun r hr => up r (by linarith))

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace K]

lemma chainCoordinates (ρ : Y → Y → ℝ) (_pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z)) (s : ℝ) (hs : 0 < s) :
    ∃ (B : Type) (_ : MetricSpace B) (_ : CompleteSpace B) (_ : IsUltrametricDist B)
      (p : Y → B), DenseRange p ∧ ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0 := by
  apply completeCoordinates (fun x y : Y => max (ρ x y - s) 0)
  · exact fun _ _ => le_max_right _ _
  · intro x
    simp [self,hs.le]
  · intro x y
    rw [symm x y]
  intro x y z
  rcases le_max_iff.mp (tri x y z) with e|e
  · exact le_max_of_le_left (max_le_max (sub_le_sub_right e _) le_rfl)
  exact le_max_of_le_right (max_le_max (sub_le_sub_right e _) le_rfl)

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- The compact comparator automatically attains with every unbounded
test space, since every separation is infinite. -/
lemma atInfinity [CompactSpace X] [Nonempty X] [Nonempty Z]
    (hu : ¬ Bornology.IsBounded (univ : Set Z)) : AchievesDistance X Z := by
  let x₀ := Classical.arbitrary X
  let z₀ := Classical.arbitrary Z
  have il : Isometry (fun x : X => (x,z₀)) := Isometry.of_dist_eq (by
    intro x y
    simp [Prod.dist_eq,dist_nonneg])
  have ir : Isometry (fun z : Z => (x₀,z)) := Isometry.of_dist_eq (by
    intro x y
    simp [Prod.dist_eq,dist_nonneg])
  refine ⟨⟨X × Z,inferInstance,_,_,il,ir⟩,fun e => ?_⟩
  suffices separation e = ⊤ by rw [this]; exact le_top
  by_contra ne
  let r := (separation e).toReal + 1
  have hr : separation e < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt ne).mpr (lt_add_one _)
  let _ := e.metric
  choose f hf using (near e r hr).2
  obtain ⟨t,bd⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  apply hu
  refine Metric.isBounded_iff.mpr ⟨t + 2*r,fun x _ y _ => ?_⟩
  exact (cross e r _ _ _ _ (hf x) (hf y)).2.le.trans
    (add_le_add_left (bd (mem_univ _) (mem_univ _)) _)

set_option maxHeartbeats 800000 in

lemma unboundedCut [CompactSpace X] [Nonempty X]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (hu : ¬ Bornology.IsBounded (univ : Set Y))
    (ρ : Y → Y → ℝ) (pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (weak : ∀ x y, ρ x y ≤ dist x y)
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (x y : Y) (s : ℝ) (hs : 0 < s) (cut : ρ x y = s)
    (bdry : ∀ u v, s < dist u v → s < ρ u v ∧ dist u v ≤ ρ u v + s) : False := by
  classical
  have : Nonempty Y := ⟨x⟩
  let t := s/2
  have ht : 0 < t := half_pos hs
  have st : s = 2*t := by dsimp [t]; ring
  obtain ⟨B,mb,_,_,p,_,eq⟩ := chainCoordinates ρ pos self symm tri s hs
  let I := range p
  let b : I → B := Subtype.val
  let q : Y → I := rangeFactorization p
  have ni : Nonempty I := ⟨q x⟩
  obtain ⟨W,nw,mw,c,hc,_,cap,sep,gap,layer⟩ := makeBlock Y 1 one_pos t ht
  obtain ⟨mz,cz,inside,out⟩ := blocks b t (s+t) ht (by linarith) cap sep
  let _ : PseudoMetricSpace (I × W) := mz.toPseudoMetricSpace
  let _ : Bornology (I × W) := mz.toPseudoMetricSpace.toBornology
  have unbd : ¬ Bornology.IsBounded (univ : Set (I × W)) := by
    intro bd
    obtain ⟨u,hu'⟩ := Metric.isBounded_iff.mp bd
    let w := Classical.arbitrary W
    apply hu
    refine Metric.isBounded_iff.mpr ⟨max s (u+s),fun a _ d _ => ?_⟩
    by_cases small : dist a d ≤ s
    · exact le_max_of_le_left small
    obtain ⟨l,hb⟩ := bdry _ _ (not_le.mp small)
    have e := (le_max_left (ρ a d - s) 0).trans_eq (eq a d).symm
    by_cases h : q a = q d
    · have h' : p a = p d := congrArg b h
      rw [h',dist_self] at e
      exact le_max_of_le_left (by linarith)
    have h' := hu' (mem_univ (q a,w)) (mem_univ (q d,w))
    rw [out _ _ _ _ h] at h'
    change s + t + dist (p a) (p d) ≤ u at h'
    exact le_max_of_le_right (by linarith)
  have thick (δ : ℝ) (hd : 0 < δ) : ∃ ν : Y → W, Function.Injective ν ∧
      ∀ i : I, ∀ y w, w ≠ ν y → t-δ ≤ dist (i,ν y) (i,w) := by
    obtain ⟨ν,inj,h⟩ := layer δ hd
    exact ⟨ν,inj,fun i a v hv => by rw [inside]; exact h _ _ hv⟩
  have matchings (δ : ℝ) (hd : 0 < δ) : ∃ l : Y → I, Function.Surjective l ∧
      (∀ a d, l a = l d ↔ p a = p d) ∧ ∀ a, dist (p a) (b (l a)) < δ/2 :=
    ⟨q,rangeFactorization_surjective,fun _ _ => ⟨congrArg b,fun e => Subtype.ext e⟩,
      fun a => by change dist (p a) (p a) < δ/2; rw [dist_self]; positivity⟩
  obtain ⟨E,best⟩ := narrow p b s t ht st ρ weak eq bdry matchings
    (fun i u v => (inside i u v).trans_le (cap u v)) out thick (transfer _ (atInfinity unbd))
  obtain ⟨l,w,low,close⟩ := cloudLabels ρ weak tri b c s t ht st
    (fun i u v e => (inside i u v).trans_lt ((gap u v).mpr e)) out E best
  have h : l x = l y := by
    by_contra neq
    have diff : b (l x) ≠ b (l y) := fun e => neq (Subtype.ext e)
    have d := (sharpen ρ dom s hs l b low _ _ neq).trans_eq cut
    linarith [dist_pos.mpr diff]
  have same : c (w x) = c (w y) := by
    have := hc (w x)
    have := hc (w y)
    omega
  exact cut.ge.not_gt (close x y h same)

end

section
variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

lemma boundedCut [CompactSpace X] [Nonempty X] [Infinite Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (bd : Bornology.IsBounded (univ : Set Y))
    (ρ : Y → Y → ℝ) (pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (weak : ∀ x y, ρ x y ≤ dist x y)
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (s : ℝ) (hs : 0 < s) (above : ∀ ε : ℝ, 0 < ε → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < s+ε)
    (no : ∀ r : ℝ, 0 < r → r < s → ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r)
    (bdry : ∀ u v, s < dist u v → s < ρ u v ∧ dist u v ≤ ρ u v + s) : False := by
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp bd
  let t := max D s
  have ht : 0 < t := lt_of_lt_of_le hs (le_max_right _ _)
  have st : s ≤ 2*t := by linarith [show s ≤ t from le_max_right _ _]
  have cap (x y : Y) : dist x y ≤ t :=
    (hD (mem_univ x) (mem_univ y)).trans (le_max_left _ _)
  obtain ⟨B,mb,cb,ub,p,dp,eq⟩ := chainCoordinates ρ pos self symm tri s hs
  have : CompactSpace B := compactCoordinates p s dp ρ eq above
  exact boundedContradiction transfer p s t hs ht st cap dp ρ weak tri dom eq bdry
    (criticalPacking transfer ρ pos self symm tri weak dom s t hs ht cap no)

lemma compactIfUltra [CompactSpace X] [Nonempty X] [CompleteSpace Y] [IsUltrametricDist Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z) : CompactSpace Y := by
  classical
  by_contra nc
  have inf : Infinite Y := by
    by_contra! fin
    exact nc (by infer_instance)
  let ρ := fun x y : Y => dist x y
  have pos (x y : Y) : 0 ≤ ρ x y := dist_nonneg
  have self (x : Y) : ρ x x = 0 := dist_self x
  have symm (x y : Y) : ρ x y = ρ y x := dist_comm x y
  have tri (x y z : Y) : ρ x z ≤ max (ρ x y) (ρ y z) :=
    IsUltrametricDist.dist_triangle_max x y z
  have weak (x y : Y) : ρ x y ≤ dist x y := le_rfl
  have dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y :=
    fun _ h _ => h
  by_cases h : Bornology.IsBounded (univ : Set Y)
  · obtain ⟨D,bd⟩ := Metric.isBounded_iff.mp h
    let t := max D 1
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have cap (x y : Y) : ρ x y ≤ t :=
      (bd (mem_univ x) (mem_univ y)).trans (le_max_left _ _)
    have no : ¬ (∀ r : ℝ, 0 < r → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r) := by
      intro cover
      apply nc
      apply isCompact_univ_iff.mp
      apply TotallyBounded.isCompact_of_isClosed _ isClosed_univ
      apply Metric.totallyBounded_iff.mpr
      intro r hr
      obtain ⟨f,hf,hf'⟩ := cover r hr
      refine ⟨f,hf,fun x _ => Set.mem_iUnion₂.mpr ?_⟩
      obtain ⟨y,hy,hxy⟩ := hf' x
      exact ⟨y,hy,mem_ball.mpr hxy⟩
    obtain ⟨s,hs,above,below⟩ := criticalScale ρ no t ht cap
    exact boundedCut transfer h ρ pos self symm tri weak dom s hs above below
      (fun _ _ e => ⟨e,le_add_of_nonneg_right hs.le⟩)
  obtain ⟨x,y,ne⟩ := exists_pair_ne Y
  have hs : 0 < ρ x y := dist_pos.mpr ne
  exact unboundedCut transfer h ρ pos self symm tri weak dom x y _ hs rfl
    (fun _ _ e => ⟨e,le_add_of_nonneg_right hs.le⟩)

/-- MO 434611 holds for every complete ultrametric Y and every compact X,
including the empty comparator. -/
lemma ultrametricCase [CompactSpace X] [CompleteSpace Y] [IsUltrametricDist Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z],
      AchievesDistance X Z → AchievesDistance Y Z) : CompactSpace Y := by
  rcases isEmpty_or_nonempty X with emp | ne
  · apply compactIfUltra (X := Unit)
    intro Z _ _ _ _
    exact transfer Z (emptyAttains X Z)
  exact compactIfUltra (X := X) (fun Z _ _ _ => transfer Z)

end

end Ghd.GapProbe
end

section
namespace Ghd

open OMA.S_mo_434611 Set Metric

/-- The statements of the lemmas that are used from the reduction mo-434611.R2. They are proved above; see Ghd.reused. -/
structure R2 : Prop where
  upperDense {X Z : Type} [MetricSpace X] [MetricSpace Z] {P : Type} [Nonempty P] (f : P → X) (g : P → Z)
      (sf : DenseRange f) (sg : Function.Surjective g)
      (r : ℝ) (rp : 0 < r)
      (dis : ∀ p q, |dist (f p) (f q) - dist (g p) (g q)| ≤ 2*r) :
      ∃ e : CommonEmbedding X Z, separation e ≤ ENNReal.ofReal r
  near {X Z : Type} [MetricSpace X] [MetricSpace Z] (e : CommonEmbedding X Z) (t : ℝ) (h : separation e < ENNReal.ofReal t) :
      letI := e.metric
      (∀ x, ∃ z, dist (e.left x) (e.right z) < t) ∧
      (∀ z, ∃ x, dist (e.left x) (e.right z) < t)
  cross {X Z : Type} [MetricSpace X] [MetricSpace Z] (e : CommonEmbedding X Z) (r : ℝ) (x y : X) (z w : Z) :
      letI := e.metric
      dist (e.left x) (e.right z) < r → dist (e.left y) (e.right w) < r →
        dist x y < dist z w + 2*r ∧ dist z w < dist x y + 2*r
  optimalLimit {Y Z : Type} [MetricSpace Y] [MetricSpace Z] [Nonempty Y] [Nonempty Z] (t : ℝ) (ht : 0 < t)
      (approx : ∀ δ : ℝ, 0 < δ → ∃ (P : Type) (_ : Nonempty P) (f : P → Y) (g : P → Z),
        Function.Surjective f ∧ Function.Surjective g ∧
        ∀ p q, |dist (f p) (f q) - dist (g p) (g q)| ≤ t + δ)
      (att : AchievesDistance Y Z) :
      ∃ e : CommonEmbedding Y Z, ∀ r : ℝ, t < 2*r → separation e < ENNReal.ofReal r
  colors (X : Type) [MetricSpace X] [CompactSpace X] (t : ℝ) (ht : 0 < t) :
      ∃ (m : ℕ) (_ : 0 < m) (c : X → ℕ), (∀ x, c x < m) ∧
        ∀ x y, c x = c y → dist x y < t
  packing {X Z : Type} [MetricSpace X] [MetricSpace Z] [CompactSpace X] (e : CommonEmbedding X Z) (r b : ℝ)
      (he : separation e < ENNReal.ofReal r)
      (spread : ∀ d < b, ∃ z : ℕ → Z, ∀ i j, i ≠ j → d ≤ dist (z i) (z j)) :
      b ≤ 2*r
  emptyAttains (X Z : Type) [MetricSpace X] [MetricSpace Z] [IsEmpty X] [Nonempty Z] :
      AchievesDistance X Z
  uniformlyDiscrete {A : Type} [MetricSpace A] {s : ℝ} (hs : 0 < s)
      (sep : ∀ x y : A, x ≠ y → s ≤ dist x y) : CompleteSpace A
  makeBlock (Y : Type) [Nonempty Y] (m : ℕ) (hm : 0 < m)
      (t : ℝ) (ht : 0 < t) :
      ∃ (W : Type) (_ : Nonempty W) (_ : MetricSpace W) (c : W → ℕ),
        (∀ w, c w < m) ∧ (∀ j < m, ∃ w, c w = j) ∧
        (∀ u v : W, dist u v ≤ t) ∧
        (∀ u v : W, u ≠ v → t/2 ≤ dist u v) ∧
        (∀ u v : W, dist u v < t ↔ c u = c v) ∧
        ∀ δ : ℝ, 0 < δ → ∃ f : Y → W, Function.Injective f ∧
          ∀ y w, w ≠ f y → t-δ ≤ dist (f y) w
  compactProbe {K : Type} [MetricSpace K] (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
      (Y : Type) [Infinite Y] [CompactSpace K] (k₀ : K) (many : Prop)
      (t a : ℝ) (ht : 0 < t) (ha : t ≤ a) :
      ∃ (I W : Type) (_ : Countable I) (_ : Nonempty I) (_ : Nonempty W)
        (b : I → K) (c : W → ℕ) (_ : MetricSpace (I × W)),
        CompleteSpace (I × W) ∧ AchievesDistance X (I × W) ∧ DenseRange b ∧
        (∀ i j, b i = b j → IsOpen {b i} → i = j) ∧
        (many → ¬ IsOpen {k₀} → {i | b i = k₀}.Infinite) ∧
        (¬ many → ∀ k, {i | b i = k}.Finite) ∧
        (range c).Finite ∧
        (∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t) ∧
        (∀ i : I, ∀ u v : W, c u = c v → dist (i,u) (i,v) < t) ∧
        (∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = a + dist (b i) (b j)) ∧
        ∀ δ : ℝ, 0 < δ → ∃ ν : Y → W, Function.Injective ν ∧
          ∀ i : I, ∀ y w, w ≠ ν y → t-δ ≤ dist (i,ν y) (i,w)
  highLayer {Y : Type} {I W : Type} [MetricSpace (I × W)] (l : Y → I) (sl : Function.Surjective l) (ν : Y → W)
      (inj : Function.Injective ν) (a : ℝ)
      (high : ∀ i : I, ∀ y w, w ≠ ν y → a ≤ dist (i,ν y) (i,w)) :
      ∃ f : I × W → Y, Function.Surjective f ∧ (∀ i w, l (f (i,w)) = i) ∧
        ∀ i u v, f (i,u) ≠ f (i,v) → a ≤ dist (i,u) (i,v)
  atInfinity {X Z : Type} [MetricSpace X] [MetricSpace Z] [CompactSpace X] [Nonempty X] [Nonempty Z]
      (hu : ¬ Bornology.IsBounded (univ : Set Z)) : AchievesDistance X Z
  ultrametricCase {X Y : Type} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompleteSpace Y] [IsUltrametricDist Y]
      (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z],
        AchievesDistance X Z → AchievesDistance Y Z) : CompactSpace Y

end Ghd
end

section
namespace Ghd

open OMA.S_mo_434611 Set Function

/-- One strip can absorb every target outside the prescribed injection. -/
theorem slide {Y W : Type} [Infinite Y] (a : W ↪ Y) (v : Y ↪ W) (n : ℕ) :
    ∃ e : (ℕ × Y) ≃ W, ∀ i y, i ≠ n → ∃ z, e (i,y) = v z := by
  have size : Cardinal.mk (ℕ × Y) ≤ Cardinal.mk Y := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat, Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk Y)]
  obtain ⟨b⟩ := (show Nonempty ((ℕ × Y) ↪ Y) from size)
  let back (w : W) := (n, a w)
  have hi : Injective back := fun _ _ h => a.injective (congrArg Prod.snd h)
  obtain ⟨f, hf, ok⟩ := Embedding.schroeder_bernstein_of_rel
    (v.injective.comp b.injective) hi
    (fun p w => p.1 ≠ n → ∃ z, w = v z)
    (fun p _ => ⟨b p, rfl⟩) (fun _ h => (h rfl).elim)
  exact ⟨Equiv.ofBijective f hf, fun i y => ok (i,y)⟩

theorem levels (u : ℝ) (hu : 0 < u) :
    ∃ h : ℕ → ℝ, h 0 = u ∧ (∀ n, 0 < h n ∧ h n ≤ u) ∧
      ∀ δ : ℝ, 0 < δ → ∃ n, h n < δ := by
  refine ⟨fun n => u * (1 / ((n : ℝ) + 1)), by simp, ?_, ?_⟩
  · intro n
    have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    exact ⟨by positivity, mul_le_of_le_one_right hu.le h⟩
  · intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / u by positivity)
    exact ⟨n, by dsimp only; rw [mul_comm]; exact (lt_div_iff₀ hu).mp hn⟩

/-- State the table before installing the metric, especially on sums and products. -/
theorem table (R : R2) {Z : Type} (d : Z → Z → ℝ) (b : ℝ) (hb : 0 < b)
    (zero : ∀ x, d x x = 0) (sym : ∀ x y, d x y = d y x)
    (low : ∀ x y, x ≠ y → b ≤ d x y)
    (tri : ∀ x y z, x ≠ y → y ≠ z → d x z ≤ d x y + d y z) :
    ∃ _ : MetricSpace Z, CompleteSpace Z ∧ ∀ x y : Z, dist x y = d x y := by
  let M : MetricSpace Z := {
    dist := d
    dist_self := zero
    dist_comm := sym
    dist_triangle := by
      intro x y z
      by_cases h : x = y
      · simp [h, zero]
      by_cases k : y = z
      · simp [k, zero]
      exact tri x y z h k
    eq_of_dist_eq_zero := fun {x y} e => Classical.byContradiction fun h =>
      (hb.trans_le (low x y h)).ne' e }
  exact ⟨M, R.uniformlyDiscrete (A := Z) hb low, fun _ _ => rfl⟩

def Transfer (X Y : Type) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z],
    AchievesDistance X Z → AchievesDistance Y Z

def MapAt (A B : Type) [MetricSpace A] [MetricSpace B] (d : ℝ) : Prop :=
  ∃ f : A → B, Surjective f ∧ ∀ x y, |dist (f x) (f y) - dist x y| ≤ d

/-- Both directions are needed. In the second direction the test is the separated side. -/
def LimitLaw : Prop :=
  (∀ (A B : Type) [MetricSpace A] [MetricSpace B] [Nonempty A] [Nonempty B]
    (t b : ℝ), 0 < t → t < b → (∀ x y : B, x ≠ y → b ≤ dist x y) →
    (∀ δ : ℝ, 0 < δ → MapAt A B (t+δ)) →
    (AchievesDistance B A ∨ AchievesDistance A B) → MapAt A B t) ∧
  (∀ (X Z : Type) [MetricSpace X] [MetricSpace Z] (d : ℝ), 0 < d →
    (∀ e : CommonEmbedding X Z, ∀ r : ℝ, separation e < ENNReal.ofReal r → d ≤ 2*r) →
    (∃ (P : Type) (_ : Nonempty P) (f : P → X) (g : P → Z),
      Surjective f ∧ Surjective g ∧ ∀ p q, |dist (f p) (f q) - dist (g p) (g q)| ≤ d) →
    AchievesDistance X Z)

def PathScale (Y : Type) [MetricSpace Y] (G : SimpleGraph Y) (s : ℝ) : Prop :=
  0 < s ∧ G.Connected ∧ ∀ x y : Y, dist x y = s * (G.dist x y : ℝ)

def Rest {Y : Type} (a b : Y) := {x : Y // x ≠ a ∧ x ≠ b}

/-- The ordinary vertices retain their exact graph distances. -/
def EdgeLaw : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X]
    (G : SimpleGraph Y) (s : ℝ), PathScale Y G s →
    (∀ n : ℕ, ∃ x y, n < G.dist x y) → Transfer X Y →
    ∀ a b, G.Adj a b →
    ∃ (p : Y) (f : Rest a b → Y), (∀ y, y = p ∨ ∃ x, f x = y) ∧
      (∀ x y, G.dist (f x) (f y) = G.dist x.val y.val) ∧
      ∀ x, min (G.dist x.val a) (G.dist x.val b) ≤ G.dist (f x) p ∧
        G.dist (f x) p ≤ min (G.dist x.val a) (G.dist x.val b) + 1

def GraphLaw : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X] [Infinite Y]
    (G : SimpleGraph Y) (s : ℝ), PathScale Y G s →
    ((∀ y, (G.neighborSet y).Finite) ∨
     (G.IsAcyclic ∧ ∀ n : ℕ, ∃ x y, n < G.dist x y)) → Transfer X Y → False

/-- Labels of different used colors are H apart. Uncolored labels can all go
to an eccentricity minimizer. In the lower tests every label has a color. -/
def CapLaw : Prop :=
  ∀ (X Z : Type) [MetricSpace X] [MetricSpace Z] [CompactSpace X] [Nonempty X] [Nonempty Z]
    (c H : ℝ), 0 < c → c ≤ H → (∀ z w : Z, dist z w ≤ H) →
    (∀ d < H, ∃ z : ℕ → Z, ∀ i j, i ≠ j → d ≤ dist (z i) (z j)) →
    (∀ ε : ℝ, 0 < ε → ∃ z : Z, ∀ w, dist z w ≤ c + ε) →
    ∀ (m : ℕ) (l : X → Fin m), (∀ x y, l x = l y → dist x y ≤ H) →
    (∃ k : Z → Option (Fin m), (∀ i, ∃ z, k z = some i) ∧
      (∀ z w i j, k z = some i → k w = some j → i ≠ j → dist z w = H) ∧
      (∀ z w i, k z = some i → k w = none → c ≤ dist z w)) →
    AchievesDistance X Z

def Spectrum (Y : Type) [MetricSpace Y] : Set ℝ :=
  {r | ∃ x y : Y, x ≠ y ∧ dist x y = r}

/-- r is a lower bound on the next distance. It need not occur. -/
structure Band (Y : Type) [MetricSpace Y] (s r : ℝ) : Prop where
  finite : (Spectrum Y).Finite
  pos : 0 < s
  gap : s < r
  top : r ≤ 2*s
  hit : ∃ x y : Y, dist x y = s
  bounds : ∀ x y : Y, x ≠ y → s ≤ dist x y ∧ dist x y ≤ 2*s
  jump : ∀ x y : Y, s < dist x y → r ≤ dist x y

def BelowTop (Y : Type) [MetricSpace Y] (s : ℝ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (l : Y → I), ∀ x y, l x = l y → dist x y < 2*s

/-- Normalize the finite spectrum and rule out a finite cover below the top. -/
def FiniteLaw : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X]
    [Infinite Y] [CompleteSpace Y], Transfer X Y →
    ((∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x y : Y, x ≠ y → dist x y = a ∨ dist x y = b) ∨
     (∃ a : ℝ, 0 < a ∧ (Spectrum Y).Finite ∧
       ∀ x y : Y, x ≠ y → a ≤ dist x y ∧ dist x y ≤ 2*a)) →
    ∃ s r : ℝ, Band Y s r ∧ ¬ BelowTop Y s

def NearSet (Y : Type) [MetricSpace Y] (s : ℝ) : Prop :=
  ∃ e : Y ↪ Y, ∀ i j, i ≠ j → dist (e i) (e j) = s

def Pairs (Y : Type) [MetricSpace Y] (s : ℝ) : Prop :=
  ∃ (I : Type) (e : (I × Bool) ≃ Y) (a : Y ↪ I),
    ∀ y, dist (e (a y, false)) (e (a y, true)) = s

/-- The last condition is required only in the full clique case. -/
def Fan (Y : Type) [MetricSpace Y] (s : ℝ) (full : Prop) : Prop :=
  ∃ (a : ℕ ↪ Y) (v : Y ↪ Y),
    (∀ i j, i ≠ j → s < dist (a i) (a j)) ∧
    (∀ i y, s < dist (a i) (v y)) ∧
    (full → ∀ x y, x ≠ y → s < dist (v x) (v y))

def SplitAt (Y : Type) [MetricSpace Y] (s : ℝ) : Prop :=
  ∀ (I : Type) [Finite I] (a : I → Y) (v : ℕ ↪ Y),
    (∀ i j, i ≠ j → s < dist (a i) (a j)) →
    (∀ i n, s < dist (a i) (v n)) →
    ∃ l : Y → Option I, Surjective l ∧ ∀ x y, l x ≠ l y → s < dist x y

def ForceLaw : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X]
    [Infinite Y] (s r : ℝ), Band Y s r → Transfer X Y → SplitAt Y s

def ClassLaw : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [Infinite Y] (s r : ℝ),
    Band Y s r → SplitAt Y s → NearSet Y s ∨ Fan Y s False

def MatchLaw : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [Infinite Y] (s r : ℝ),
    Band Y s r → Pairs Y s ∨ Fan Y s True

def Neighbors (Y : Type) [MetricSpace Y] (s : ℝ) : Prop :=
  ∀ x : Y, ∃ y, dist x y = s

/-- Two tests using distances below their limiting values. -/
def LowLaw : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X]
    [Infinite Y] (s r : ℝ), Band Y s r → Transfer X Y →
    (NearSet Y s → BelowTop Y s) ∧ (Pairs Y s → Neighbors Y s)

def HighLaw : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X]
    [Infinite Y] (s r : ℝ), Band Y s r → Transfer X Y →
    ∀ full : Prop, Fan Y s full → (full ∨ Neighbors Y s) → False

end Ghd
end

section
namespace Ghd

open OMA.S_mo_434611 Set Metric

/-- Also covers empty Z. For fixed empty X every embedding has the same separation. -/
private theorem emptyLeft (X Z : Type) [MetricSpace X] [MetricSpace Z] [IsEmpty X] :
    AchievesDistance X Z := by
  let E : CommonEmbedding X Z :=
    ⟨Z, inferInstance, isEmptyElim, id, Isometry.of_dist_eq (fun x _ => isEmptyElim x),
      isometry_id⟩
  refine ⟨E, fun e => ?_⟩
  rcases isEmpty_or_nonempty Z with h | h
  · have hz : separation E = 0 := by
      let _ := E.metric
      change hausdorffEDist (range E.left) (range E.right) = 0
      rw [range_eq_empty, range_eq_empty, hausdorffEDist_self]
    rw [hz]
    exact bot_le
  · have hz : separation e = ⊤ := by
      let _ := e.metric
      change hausdorffEDist (range e.left) (range e.right) = ⊤
      rw [hausdorffEDist_comm, range_eq_empty e.left, hausdorffEDist_empty (range_nonempty _)]
    rw [hz]
    exact le_top

/-- H1 follows from the ten parts, which are proved below. -/
theorem target
    (lim : LimitLaw)
    (edge : LimitLaw → EdgeLaw)
    (graph : EdgeLaw → GraphLaw)
    (cap : LimitLaw → CapLaw)
    (fin : LimitLaw → FiniteLaw)
    (force : LimitLaw → ForceLaw)
    (classes : ClassLaw)
    (pairs : MatchLaw)
    (low : LimitLaw → CapLaw → LowLaw)
    (high : LimitLaw → CapLaw → HighLaw) :
    OMA.R_mo_434611_R3.H1 := by
  intro X Y _ _ _ _ k transfer casesY
  rcases finite_or_infinite Y with h | h
  · infer_instance
  suffices bad : ∀ (A : Type) [MetricSpace A] [CompactSpace A] [Nonempty A],
      Transfer A Y → False by
    exfalso
    rcases isEmpty_or_nonempty X with hx | hx
    · exact bad Unit (fun Z _ _ _ => transfer Z (emptyLeft X Z))
    · exact bad X transfer
  intro A _ _ _ tr
  rcases casesY with ⟨G,s,hs,hc,hd,kind⟩ | bounded
  · exact graph (edge lim) A Y G s ⟨hs,hc,hd⟩ kind tr
  obtain ⟨s,r,B,no⟩ := fin lim A Y tr bounded
  have lower := low lim (cap lim) A Y s r B tr
  have upper := high lim (cap lim) A Y s r B tr
  rcases classes Y s r B (force lim A Y s r B tr) with near | fan
  · exact no (lower.1 near)
  rcases pairs Y s r B with matching | clique
  · exact upper False fan (Or.inr (lower.2 matching))
  · exact upper True clique (Or.inl trivial)

end Ghd
end

section
namespace Ghd.Limit

open Ghd OMA.S_mo_434611 Set Function Metric

variable {A B : Type} [MetricSpace A] [MetricSpace B]

private def reverseEmbedding (e : CommonEmbedding A B) : CommonEmbedding B A :=
  ⟨e.Ambient, e.metric, e.right, e.left, e.right_isometry, e.left_isometry⟩

private theorem reverseSeparation (e : CommonEmbedding A B) :
    separation (reverseEmbedding e) = separation e := by
  let _ := e.metric
  exact hausdorffEDist_comm (s := range e.right) (t := range e.left)

private theorem reverseAttainment (h : AchievesDistance A B) : AchievesDistance B A := by
  obtain ⟨e, best⟩ := h
  refine ⟨reverseEmbedding e, fun f => ?_⟩
  rw [reverseSeparation, ← reverseSeparation f]
  exact best _

private theorem exactMap (R : R2) {t b : ℝ} (gap : t < b)
    (space : ∀ x y : B, x ≠ y → b ≤ dist x y) (e : CommonEmbedding B A)
    (bound : ∀ r : ℝ, t < 2*r → separation e < ENNReal.ofReal r) : MapAt A B t := by
  let _ := e.metric
  let r₀ := (t+b)/4
  have lo : t < 2*r₀ := by unfold r₀; linarith
  have hi : 2*r₀ < b := by unfold r₀; linarith
  obtain ⟨left, right⟩ := R.near e r₀ (bound r₀ lo)
  choose f hf using right
  -- At this radius every point has just one partner on the separated side.
  have unique (x : A) (y : B) (h : dist (e.left y) (e.right x) < r₀) : f x = y := by
    by_contra ne
    have lt := (R.cross e r₀ (f x) y x x (hf x) h).1
    rw [dist_self, zero_add] at lt
    exact (space _ _ ne).not_gt (lt.trans hi)
  refine ⟨f, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := left y
    exact ⟨x, unique x y hx⟩
  · intro x y
    by_contra fail
    obtain ⟨u, hu, small⟩ := exists_between (lt_min (lt_of_not_ge fail) lo)
    obtain ⟨err, rad⟩ := lt_min_iff.mp small
    -- At any smaller admissible radius the same map still works.
    have close (z : A) : dist (e.left (f z)) (e.right z) < u/2 := by
      obtain ⟨w, hw⟩ := (R.near e (u/2) (bound _ (by linarith only [hu]))).2 z
      rw [unique z w (hw.trans (by linarith only [rad]))]
      exact hw
    obtain ⟨h₁, h₂⟩ := R.cross e (u/2) (f x) (f y) x y (close x) (close y)
    apply err.not_ge
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂]

theorem limit (R : R2) : LimitLaw := by
  constructor
  · intro A B _ _ _ _ t b ht gap space approx att
    have best : AchievesDistance B A := att.elim id reverseAttainment
    obtain ⟨e, he⟩ := R.optimalLimit t ht (fun δ hδ => by
      obtain ⟨f, sf, hf⟩ := approx δ hδ
      exact ⟨A, inferInstance, f, id, sf, fun x => ⟨x, rfl⟩, hf⟩) best
    exact exactMap R gap space e he
  · intro X Z _ _ d hd lower rel
    obtain ⟨P, _, f, g, sf, sg, dis⟩ := rel
    obtain ⟨e, he⟩ := R.upperDense f g sf.denseRange sg (d/2) (half_pos hd) (by
      intro p q
      linarith only [dis p q])
    refine ⟨e, fun a => he.trans ?_⟩
    by_contra fail
    have lt := lt_of_not_ge fail
    obtain ⟨r, hr, small⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal lt)
    have h := lower a r ((ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt lt)).mpr hr)
    linarith

end Ghd.Limit
end

section
namespace Ghd.Edge

open Ghd OMA.S_mo_434611 Set Function Metric

variable {Y W : Type} [MetricSpace Y] [MetricSpace W] {a b : Y} {s : ℝ}

private noncomputable def radius (a b x : Y) := min (dist x a) (dist x b)

private theorem nearest (a b x : Y) :
    ∃ e, (e = a ∨ e = b) ∧ radius a b x = dist x e := by
  rcases min_choice (dist x a) (dist x b) with h | h
  · exact ⟨a, .inl rfl, h⟩
  · exact ⟨b, .inr rfl, h⟩

private theorem endpoint (hab : dist a b = s) (x : Y) {e : Y} (he : e = a ∨ e = b) :
    radius a b x ≤ dist x e ∧ dist x e ≤ radius a b x + s := by
  constructor
  · rcases he with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨v, hv, h⟩ := nearest a b x
  have hve : dist v e ≤ s := by
    rw [← hab]
    rcases hv with hv | hv <;> rcases he with he | he <;>
      simp [hv, he, dist_comm, dist_nonneg]
  rw [h]
  exact (dist_triangle x v e).trans (add_le_add_right hve _)

private theorem radial (hab : dist a b = s) (x y : Y) :
    radius a b x ≤ dist x y + radius a b y ∧
    dist x y ≤ radius a b x + s + radius a b y := by
  obtain ⟨e, he, h⟩ := nearest a b y
  obtain ⟨lo, hi⟩ := endpoint hab x he
  rw [h]
  exact ⟨lo.trans (dist_triangle x y e),
    (dist_triangle_right x y e).trans (add_le_add_left hi _)⟩

-- Replace the edge by a block and keep all ordinary distances.
private noncomputable def cost (a b : Y) (s : ℝ) :
    Rest a b ⊕ W → Rest a b ⊕ W → ℝ
  | .inl x, .inl y => dist x.val y.val
  | .inl x, .inr _ => radius a b x.val + s/2
  | .inr _, .inl y => radius a b y.val + s/2
  | .inr u, .inr v => dist u v

private theorem install (R : R2) (hs : 0 < s) (hab : dist a b = s)
    (sep : ∀ x y : Y, x ≠ y → s ≤ dist x y)
    (cap : ∀ u v : W, dist u v ≤ s/2)
    (low : ∀ u v : W, u ≠ v → s/2/2 ≤ dist u v) :
    ∃ _ : MetricSpace (Rest a b ⊕ W), CompleteSpace (Rest a b ⊕ W) ∧
      ∀ x y : Rest a b ⊕ W, dist x y = cost a b s x y := by
  have pos (x : Rest a b) : s ≤ radius a b x.val :=
    le_min (sep _ _ x.property.1) (sep _ _ x.property.2)
  apply table R (cost a b s) (s/2/2) (by positivity)
  · rintro (x | u) <;> simp [cost]
  · rintro (x | u) (y | v) <;> simp [cost, dist_comm]
  · rintro (x | u) (y | v) h <;> simp only [cost]
    · have ne : x.val ≠ y.val := fun e => h (congrArg Sum.inl (Subtype.ext e))
      linarith only [hs, sep _ _ ne]
    · linarith only [hs, pos x]
    · linarith only [hs, pos y]
    · exact low u v (fun e => h (congrArg Sum.inr e))
  · rintro (x | u) (y | v) (z | w) _ _ <;> simp only [cost]
    · exact dist_triangle _ _ _
    · linarith only [(radial hab x.val y.val).1]
    · linarith only [(radial hab x.val z.val).2]
    · exact le_add_of_nonneg_right dist_nonneg
    · rw [dist_comm y.val z.val]
      linarith only [(radial hab z.val y.val).1]
    · linarith only [hs, cap u w, pos y]
    · exact le_add_of_nonneg_left dist_nonneg
    · exact dist_triangle _ _ _

private theorem approximate [MetricSpace (Rest a b ⊕ W)]
    (hd : ∀ x y : Rest a b ⊕ W, dist x y = cost a b s x y)
    (hab : dist a b = s) (cap : ∀ u v : W, dist u v ≤ s/2)
    {δ : ℝ} (hδ : 0 < δ) (ν : Bool → W) (inj : Injective ν)
    (high : ∀ i w, w ≠ ν i → s/2 - δ ≤ dist (ν i) w) :
    MapAt (Rest a b ⊕ W) Y (s/2 + δ) := by
  classical
  let g (w : W) := if w = ν true then b else a
  have budget : 0 ≤ s/2 + δ := by
    linarith only [hδ, cap (ν true) (ν true), dist_self (ν true)]
  have cross (x : Rest a b) (w : W) :
      |dist x.val (g w) - (radius a b x.val + s/2)| ≤ s/2 + δ := by
    have he : g w = a ∨ g w = b := by unfold g; split <;> simp
    obtain ⟨lo, hi⟩ := endpoint hab x.val he
    rw [abs_le]
    constructor <;> linarith
  refine ⟨Sum.elim (fun x : Rest a b => x.val) g, ?_, ?_⟩
  · intro y
    by_cases ha : y = a
    · have ne : ν false ≠ ν true := inj.ne (by decide)
      exact ⟨.inr (ν false), by simp [Sum.elim_inr, g, ne, ha]⟩
    by_cases hb : y = b
    · exact ⟨.inr (ν true), by simp [Sum.elim_inr, g, hb]⟩
    exact ⟨.inl ⟨y, ha, hb⟩, rfl⟩
  · rintro (x | u) (y | v) <;> rw [hd] <;> simp only [Sum.elim_inl, Sum.elim_inr, cost]
    · simpa only [sub_self, abs_zero] using budget
    · exact cross x v
    · rw [dist_comm (g u)]
      exact cross y u
    · rw [abs_le]
      constructor
      · linarith only [cap u v, hδ, dist_nonneg (x := g u) (y := g v)]
      have same : 0 - dist u v ≤ s/2 + δ := (sub_le_self _ dist_nonneg).trans budget
      unfold g
      split_ifs with hu hv hv
      · rwa [dist_self]
      · rw [hu, dist_comm b a, hab]
        linarith only [high true v hv]
      · rw [hv, dist_comm u, hab]
        linarith only [high true u hu]
      · rwa [dist_self]

-- A single finite-error surjection already witnesses unboundedness.
private theorem unbounded {Z : Type} [MetricSpace Z] {G : SimpleGraph Y}
    (scale : PathScale Y G s) (far : ∀ n : ℕ, ∃ x y, n < G.dist x y)
    {t : ℝ} (h : MapAt Z Y t) : ¬ Bornology.IsBounded (univ : Set Z) := by
  intro bounded
  obtain ⟨D, bd⟩ := Metric.isBounded_iff.mp bounded
  obtain ⟨f, onto, err⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt ((D+t)/s)
  obtain ⟨x, y, hxy⟩ := far n
  obtain ⟨u, rfl⟩ := onto x
  obtain ⟨v, rfl⟩ := onto y
  have big := (div_lt_iff₀ scale.1).mp (hn.trans (Nat.cast_lt.mpr hxy))
  have small := (abs_le.mp (err u v)).2
  rw [scale.2.2] at small
  linarith only [big, small, bd (mem_univ u) (mem_univ v)]

private theorem rigid (hs : 0 < s) {m n : ℕ}
    (h : |s * (m : ℝ) - s * (n : ℝ)| ≤ s/2) : m = n := by
  have step {i j : ℕ} (hij : i < j) : s * (i : ℝ) + s ≤ s * (j : ℝ) := by
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hij) hs.le
  rcases lt_trichotomy m n with lt | eq | gt
  · linarith only [(abs_le.mp h).1, hs, step lt]
  · exact eq
  · linarith only [(abs_le.mp h).2, hs, step gt]

private theorem interval (hs : 0 < s) {i j k : ℕ}
    (h : |s * (k : ℝ) - (min (s * (i : ℝ)) (s * (j : ℝ)) + s/2)| ≤ s/2) :
    min i j ≤ k ∧ k ≤ min i j + 1 := by
  rw [← mul_min_of_nonneg _ _ hs.le, ← Nat.cast_min, abs_le] at h
  have bounds : (↑(min i j) : ℝ) ≤ k ∧ (k : ℝ) ≤ ↑(min i j) + 1 := by
    constructor <;> apply (mul_le_mul_iff_right₀ hs).mp <;> linarith
  exact_mod_cast bounds

theorem edge (R : R2) : LimitLaw → EdgeLaw := by
  intro lim X Y _ _ _ _ G s scale far transfer a b adj
  have hs := scale.1
  have ht : 0 < s/2 := half_pos hs
  have hab : dist a b = s := by
    rw [scale.2.2, SimpleGraph.dist_eq_one_iff_adj.mpr adj, Nat.cast_one, mul_one]
  have sep (x y : Y) (ne : x ≠ y) : s ≤ dist x y := by
    have h : 1 ≤ G.dist x y := Nat.one_le_iff_ne_zero.mpr
      (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨ne, scale.2.1 x y⟩)
    rw [scale.2.2]
    exact le_mul_of_one_le_right hs.le (by exact_mod_cast h)
  obtain ⟨W, nw, mw, c, hc, _, cap, low, gap, layer⟩ := R.makeBlock Bool 1 one_pos _ ht
  obtain ⟨M, complete, hd⟩ := install R hs hab sep cap low
  let w : W := Classical.choice nw
  let _ : Nonempty Y := ⟨a⟩
  have maps (δ : ℝ) (hδ : 0 < δ) : MapAt (Rest a b ⊕ W) Y (s/2 + δ) := by
    obtain ⟨ν, inj, high⟩ := layer δ hδ
    exact approximate hd hab cap hδ ν inj high
  have att := transfer _ (R.atInfinity (unbounded scale far (maps 1 one_pos)))
  obtain ⟨f, onto, err⟩ := lim.1 _ _ _ _ ht (half_lt_self hs) sep maps (.inl att)
  refine ⟨f (.inr w), fun x => f (.inl x), ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x | u, rfl⟩ := onto y
    · exact .inr ⟨x, rfl⟩
    left
    by_contra ne
    have small := (abs_le.mp (err (.inr u) (.inr w))).2
    rw [hd, cost] at small
    have zero (v : W) : c v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hc v))
    have strict := (gap u w).mpr ((zero u).trans (zero w).symm)
    linarith only [small, strict, sep _ _ ne]
  · intro x y
    have h := err (.inl x) (.inl y)
    rw [hd, cost, scale.2.2, scale.2.2] at h
    exact rigid hs h
  · intro x
    have h := err (.inl x) (.inr w)
    rw [hd, cost, radius, scale.2.2, scale.2.2, scale.2.2] at h
    exact interval hs h

end Ghd.Edge
end

section
namespace Ghd.Graph

open Ghd OMA.S_mo_434611 Set Function Metric

variable {Y : Type} {G : SimpleGraph Y} {u v a b : Y}

private theorem splitDist (C : G.Connected) {w : G.Walk u v}
    (hw : w.length = G.dist u v) (i : ℕ) (hi : i ≤ w.length) :
    G.dist u (w.getVert i) = i ∧ G.dist (w.getVert i) v = G.dist u v - i := by
  have l := SimpleGraph.dist_le (w.take i)
  have r := SimpleGraph.dist_le (w.drop i)
  rw [w.take_length, inf_eq_left.mpr hi] at l
  rw [w.drop_length] at r
  have t : G.dist u v ≤ G.dist u (w.getVert i) + G.dist (w.getVert i) v :=
    C.dist_triangle
  omega

private theorem firstStep (C : G.Connected) (h : u ≠ v) :
    ∃ x, G.Adj u x ∧ G.dist x v + 1 = G.dist u v := by
  obtain ⟨w, hw⟩ := C.exists_walk_length_eq_dist u v
  have hd := C.pos_dist_of_ne h
  have hl : 1 ≤ w.length := by omega
  obtain ⟨l, r⟩ := splitDist C hw 1 hl
  exact ⟨_, SimpleGraph.dist_eq_one_iff_adj.mp l, by omega⟩

private def disk (G : SimpleGraph Y) (n : ℕ) (y : Y) : Set Y :=
  {x | G.dist y x ≤ n}

private theorem diskFinite (C : G.Connected) (hf : ∀ y, (G.neighborSet y).Finite)
    (n : ℕ) (y : Y) : (disk G n y).Finite := by
  induction n generalizing y with
  | zero =>
    refine (finite_singleton y).subset fun x hx => ?_
    exact mem_singleton_iff.mpr (C.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)).symm
  | succ n ih =>
    have h := (hf y).biUnion (t := disk G n) fun x _ => ih x
    refine (h.insert y).subset fun x hx => ?_
    by_cases e : y = x
    · exact mem_insert_iff.mpr (.inl e.symm)
    obtain ⟨z, hz, hd⟩ := firstStep C e
    refine mem_insert_iff.mpr (.inr (mem_iUnion₂.mpr ⟨z, hz, ?_⟩))
    change G.dist y x ≤ n + 1 at hx
    change G.dist z x ≤ n
    omega

-- Removing just b leaves a as the representative of p.
private theorem shrink (y : Rest a b) (hy : (disk G 2 y.val).Finite)
    (ha : a ∈ disk G 2 y.val) (hb : b ∈ disk G 2 y.val) (hab : G.Adj a b)
    (p : Y) (f : Rest a b → Y) (cover : ∀ z, z = p ∨ ∃ x, f x = z)
    (iso : ∀ x z, G.dist (f x) (f z) = G.dist x.val z.val) :
    (disk G 2 (f y)).ncard < (disk G 2 y.val).ncard := by
  classical
  let g (x : Y) := if h : x ≠ a ∧ x ≠ b then f ⟨x, h⟩ else p
  let S := {x ∈ disk G 2 y.val | x ≠ b}
  have hS : S ⊂ disk G 2 y.val := ⟨fun _ h => h.1, fun h => (h hb).2 rfl⟩
  have fin := hy.subset hS.1
  have sub : disk G 2 (f y) ⊆ g '' S := by
    intro z hz
    rcases cover z with rfl | ⟨x, rfl⟩
    · exact ⟨a, ⟨ha, hab.ne⟩, by simp [g]⟩
    · change G.dist (f y) (f x) ≤ 2 at hz
      rw [iso] at hz
      exact ⟨x.val, ⟨hz, x.property.2⟩, dif_pos x.property⟩
  exact lt_of_le_of_lt ((ncard_le_ncard sub (fin.image g)).trans (ncard_image_le fin))
    (ncard_lt_ncard hS hy)

private theorem survives (C : G.Connected) (x : Rest a b) {z : Y}
    (h : G.dist x.val z ≤ 1) : (G.deleteEdges {s(a, b)}).Reachable x.val z := by
  by_cases e : x.val = z
  · rw [e]
  have pos := C.pos_dist_of_ne e
  have adj : G.Adj x.val z := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  apply SimpleGraph.Adj.reachable
  refine SimpleGraph.deleteEdges_adj.mpr ⟨adj, ?_⟩
  simp [x.property.1, x.property.2]

-- A walk of length at most two between ordinary vertices survives deletion.
private theorem bridgeGap (C : G.Connected) (tree : G.IsAcyclic) (ab : G.Adj a b)
    (x z : Rest a b) (xa : G.Adj x.val a) (zb : G.Adj z.val b) :
    2 < G.dist x.val z.val := by
  by_contra! h
  have bridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp tree ab
  have left := survives C x (SimpleGraph.dist_eq_one_iff_adj.mpr xa).le
  have right := survives C z (SimpleGraph.dist_eq_one_iff_adj.mpr zb).le
  apply SimpleGraph.isBridge_iff.mp bridge
  refine left.symm.trans (SimpleGraph.Reachable.trans ?_ right)
  by_cases e : x.val = z.val
  · rw [e]
  obtain ⟨m, xm, hm⟩ := firstStep C e
  have zm : G.dist z.val m ≤ 1 := by rw [SimpleGraph.dist_comm]; omega
  exact (survives C x (SimpleGraph.dist_eq_one_iff_adj.mpr xm).le).trans
    (survives C z zm).symm

-- Lift the first step from p towards the image of an endpoint's neighbor.
private theorem liftNeighbor (C : G.Connected) (p : Y) (f : Rest a b → Y)
    (cover : ∀ z, z = p ∨ ∃ x, f x = z)
    (iso : ∀ x z, G.dist (f x) (f z) = G.dist x.val z.val)
    (bounds : ∀ x, min (G.dist x.val a) (G.dist x.val b) ≤ G.dist (f x) p ∧
      G.dist (f x) p ≤ min (G.dist x.val a) (G.dist x.val b) + 1)
    (x : Rest a b) (hx : G.Adj x.val a ∨ G.Adj x.val b) :
    ∃ y : Rest a b, G.dist y.val x.val ≤ 1 ∧ G.Adj p (f y) ∧
      (G.Adj y.val a ∨ G.Adj y.val b) := by
  have pos (z : Rest a b) : 0 < min (G.dist z.val a) (G.dist z.val b) :=
    lt_min (C.pos_dist_of_ne z.property.1) (C.pos_dist_of_ne z.property.2)
  have d := (pos x).trans_le (bounds x).1
  have small : min (G.dist x.val a) (G.dist x.val b) ≤ 1 :=
    min_le_iff.mpr (hx.imp (fun h => (SimpleGraph.dist_eq_one_iff_adj.mpr h).le)
      (fun h => (SimpleGraph.dist_eq_one_iff_adj.mpr h).le))
  obtain ⟨m, pm, hm⟩ := firstStep C (show p ≠ f x from
    fun e => d.ne' (C.dist_eq_zero_iff.mpr e.symm))
  rcases cover m with e | ⟨y, rfl⟩
  · exact (pm.ne' e).elim
  rw [iso, SimpleGraph.dist_comm (u := p)] at hm
  have upper := (bounds x).2
  refine ⟨y, by omega, pm, ?_⟩
  have low := (bounds y).1
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr pm.symm] at low
  have eq : min (G.dist y.val a) (G.dist y.val b) = 1 := le_antisymm low (pos y)
  rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj]
  omega

private theorem treeObstruction (C : G.Connected) (tree : G.IsAcyclic) (ab : G.Adj a b)
    (x z : Rest a b) (xa : G.Adj x.val a) (zb : G.Adj z.val b)
    (p : Y) (f : Rest a b → Y) (cover : ∀ w, w = p ∨ ∃ y, f y = w)
    (iso : ∀ y w, G.dist (f y) (f w) = G.dist y.val w.val)
    (bounds : ∀ y, min (G.dist y.val a) (G.dist y.val b) ≤ G.dist (f y) p ∧
      G.dist (f y) p ≤ min (G.dist y.val a) (G.dist y.val b) + 1) : False := by
  have lift := liftNeighbor C p f cover iso bounds
  obtain ⟨l, dl, pl, hl⟩ := lift x (.inl xa)
  obtain ⟨r, dr, pr, hr⟩ := lift z (.inr zb)
  have gap := bridgeGap C tree ab
  rw [SimpleGraph.dist_comm] at dl
  have la := hl.resolve_right fun lb => (gap x l xa lb).not_ge (dl.trans (by decide))
  have rb := hr.resolve_left fun ra => (gap r z ra zb).not_ge (dr.trans (by decide))
  have h : G.dist (f l) (f r) ≤ G.dist (f l) p + G.dist p (f r) := C.dist_triangle
  rw [iso, SimpleGraph.dist_eq_one_iff_adj.mpr pl.symm,
    SimpleGraph.dist_eq_one_iff_adj.mpr pr] at h
  exact (gap l r la rb).not_ge h

theorem graph : EdgeLaw → GraphLaw := by
  intro edge X Y _ _ _ _ _ G s scale casesY transfer
  have C := scale.2.1
  rcases casesY with hf | ⟨tree, unbounded⟩
  · have fin := diskFinite C hf
    let y := argmin fun z => (disk G 2 z).ncard
    have far (n : ℕ) : ∃ z, n < G.dist y z := by
      obtain ⟨z, hz⟩ := (fin n y).exists_notMem
      exact ⟨z, lt_of_not_ge hz⟩
    have unbounded (n : ℕ) : ∃ x z, n < G.dist x z := ⟨y, far n⟩
    obtain ⟨z, hz⟩ := far 1
    obtain ⟨w, hw⟩ := C.exists_walk_length_eq_dist y z
    have ha := (splitDist C hw 1 (by omega)).1
    have hb := (splitDist C hw 2 (by omega)).1
    have ab := w.adj_getVert_succ (i := 1) (by omega)
    let t : Rest (w.getVert 1) (w.getVert 2) :=
      ⟨y, fun e => by have := C.dist_eq_zero_iff.mpr e; omega,
        fun e => by have := C.dist_eq_zero_iff.mpr e; omega⟩
    obtain ⟨p, f, cover, iso, _⟩ := edge X Y G s scale unbounded transfer _ _ ab
    have l : w.getVert 1 ∈ disk G 2 y := ha.le.trans (by decide)
    exact not_lt_argmin (fun x => (disk G 2 x).ncard) (f t)
      (shrink t (fin 2 y) l hb.le ab p f cover iso)
  · obtain ⟨u, v, huv⟩ := unbounded 2
    obtain ⟨w, hw⟩ := C.exists_walk_length_eq_dist u v
    have ua := SimpleGraph.dist_eq_one_iff_adj.mp (splitDist C hw 1 (by omega)).1
    have ab := w.adj_getVert_succ (i := 1) (by omega)
    have bv := w.adj_getVert_succ (i := 2) (by omega)
    have d₂ := (splitDist C hw 2 (by omega)).1
    have d₃ := (splitDist C hw 3 (by omega)).1
    have ub : u ≠ w.getVert 2 := fun e => by have := C.dist_eq_zero_iff.mpr e; omega
    have va : w.getVert 3 ≠ w.getVert 1 := by
      intro e
      rw [e, SimpleGraph.dist_eq_one_iff_adj.mpr ua] at d₃
      contradiction
    obtain ⟨p, f, cover, iso, bounds⟩ := edge X Y G s scale unbounded transfer _ _ ab
    exact treeObstruction C tree ab ⟨u, ua.ne, ub⟩ ⟨_, va, bv.ne'⟩ ua bv.symm
      p f cover iso bounds

end Ghd.Graph
end

section
namespace Ghd.Cap

open Ghd OMA.S_mo_434611 Set Function Metric

private theorem extrema (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ (a b p : X) (e : ℝ), (∀ x y : X, dist x y ≤ dist a b) ∧
      (∀ y, dist p y ≤ e) ∧ ∀ x : X, ∃ y, e ≤ dist x y := by
  let E (x : X) := sSup (dist x '' (univ : Set X))
  have cont : Continuous E :=
    isCompact_univ.continuous_sSup (f := (dist : X → X → ℝ)) (continuous_fst.dist continuous_snd)
  have far (x : X) : ∃ y, E x = dist x y ∧ ∀ w, dist x w ≤ E x := by
    obtain ⟨y, _, hy, h⟩ := isCompact_univ.exists_sSup_image_eq_and_ge univ_nonempty
      (f := dist x) (continuous_const.dist continuous_id).continuousOn
    exact ⟨y, hy, fun w => (h w (mem_univ w)).trans_eq hy.symm⟩
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cont.continuousOn
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty cont.continuousOn
  obtain ⟨b, hb, _⟩ := far a
  refine ⟨a, b, p, E p, ?_, (far p).choose_spec.2, ?_⟩
  · exact fun x y => ((far x).choose_spec.2 y).trans ((ha (mem_univ x)).trans_eq hb)
  · intro x
    obtain ⟨y, hy, _⟩ := far x
    exact ⟨y, (hp (mem_univ x)).trans_eq hy⟩

private theorem matching {X Z : Type} [MetricSpace X] [MetricSpace Z] [Nonempty X]
    {c H d : ℝ} (hc : c ≤ H) (hd : H ≤ d) (hZ : ∀ z w : Z, dist z w ≤ H)
    (p : X) (diam : ∀ x y : X, dist x y - H ≤ d) (rad : ∀ x, dist p x - c ≤ d)
    {m : ℕ} (l : X → Fin m) (small : ∀ x y, l x = l y → dist x y ≤ H)
    (k : Z → Option (Fin m)) (hit : ∀ i, ∃ z, k z = some i)
    (apart : ∀ z w i j, k z = some i → k w = some j → i ≠ j → dist z w = H)
    (gap : ∀ z w i, k z = some i → k w = none → c ≤ dist z w) :
    ∃ (P : Type) (_ : Nonempty P) (f : P → X) (g : P → Z),
      Surjective f ∧ Surjective g ∧ ∀ u v, |dist (f u) (f v) - dist (g u) (g v)| ≤ d := by
  -- Only labels with empty fiber use the fallback point.
  let S (x : X) (z : Z) := k z = some (l x) ∨ (x = p ∧ ∀ y, k z ≠ some (l y))
  let P := {u : X × Z // S u.1 u.2}
  have sf : Surjective (fun u : P => u.val.1) := by
    intro x
    obtain ⟨z, hz⟩ := hit (l x)
    exact ⟨⟨(x, z), Or.inl hz⟩, rfl⟩
  refine ⟨P, sf.nonempty, fun u => u.val.1, fun u => u.val.2, sf, ?_, ?_⟩
  · intro z
    by_cases h : ∃ x, k z = some (l x)
    · obtain ⟨x, hx⟩ := h
      exact ⟨⟨(x, z), Or.inl hx⟩, rfl⟩
    · exact ⟨⟨(p, z), Or.inr ⟨rfl, fun y hy => h ⟨y, hy⟩⟩⟩, rfl⟩
  have mixed (z w : Z) (i) (hz : k z = some i) (hw : k w ≠ some i) : c ≤ dist z w := by
    cases h : k w with
    | none => exact gap z w i hz h
    | some j =>
      rw [apart z w i j hz h (fun eq => hw (h.trans (congrArg some eq.symm)))]
      exact hc
  rintro ⟨⟨x, z⟩, hx⟩ ⟨⟨y, w⟩, hy⟩
  change S x z at hx
  change S y w at hy
  change |dist x y - dist z w| ≤ d
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hZ z w, hd, dist_nonneg (x := x) (y := y)]
  rcases hx with hx | ⟨hx, hz⟩ <;> rcases hy with hy | ⟨hy, hw⟩
  · by_cases h : l x = l y
    · exact (sub_le_self _ dist_nonneg).trans ((small x y h).trans hd)
    · rw [apart z w _ _ hx hy h]
      exact diam x y
  · rw [hy, dist_comm x p]
    exact (sub_le_sub_left (mixed z w _ hx (hw x)) _).trans (rad x)
  · rw [hx, dist_comm z w]
    exact (sub_le_sub_left (mixed w z _ hy (hz y)) _).trans (rad y)
  · rw [hx, hy]
    exact (sub_le_self _ dist_nonneg).trans ((small p p rfl).trans hd)

theorem cap (R : R2) : LimitLaw → CapLaw := by
  intro lim X Z _ _ _ _ _ c H hc hH hZ spread center m l small colors
  obtain ⟨k, hit, apart, gap⟩ := colors
  obtain ⟨a, b, p, e, diam, rad, far⟩ := extrema X
  let d := max H (max (dist a b - H) (e - c))
  refine lim.2 X Z d ((hc.trans_le hH).trans_le (le_max_left _ _)) ?_ ?_
  · intro U q hq
    obtain ⟨left, right⟩ := R.near U q hq
    refine max_le (R.packing U q H hq spread) (max_le ?_ ?_)
    · obtain ⟨z, hz⟩ := left a
      obtain ⟨w, hw⟩ := left b
      linarith only [(R.cross U q a b z w hz hw).1, hZ z w]
    · -- A strict excess supplies the error for choosing a near-center label.
      by_contra h
      obtain ⟨z, hz⟩ := center (e - c - 2*q) (sub_pos.mpr (lt_of_not_ge h))
      obtain ⟨x, hx⟩ := right z
      obtain ⟨y, hy⟩ := far x
      obtain ⟨w, hw⟩ := left y
      linarith only [hy, hz w, (R.cross U q x y z w hx hw).1]
  · refine matching hH (le_max_left _ _) hZ p ?_ ?_ l small k hit apart gap
    · exact fun x y => le_max_of_le_right (le_max_of_le_left (sub_le_sub_right (diam x y) H))
    · exact fun x => le_max_of_le_right (le_max_of_le_right (sub_le_sub_right (rad x) c))

end Ghd.Cap
end

section
namespace Ghd.Fin

open Ghd OMA.S_mo_434611 Set Function Metric

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [CompactSpace X] {s r : ℝ}

private theorem largeGap {a b : ℝ} (gap : 2*a < b) (hab : a ≤ b)
    (h : ∀ x y : Y, x ≠ y → dist x y = a ∨ dist x y = b) : IsUltrametricDist Y := by
  constructor
  intro x y z
  by_cases xy : x = y
  · subst y
    exact le_max_right _ _
  by_cases yz : y = z
  · subst z
    exact le_max_left _ _
  by_cases xz : x = z
  · rw [xz, dist_self]
    exact dist_nonneg.trans (le_max_left _ _)
  by_contra! bad
  obtain ⟨p, q⟩ := max_lt_iff.mp bad
  rcases h x z xz with e | e
  · rcases h x y xy with d | d <;> linarith
  have u := (h x y xy).resolve_right (by rw [e] at p; exact p.ne)
  have v := (h y z yz).resolve_right (by rw [e] at q; exact q.ne)
  linarith [dist_triangle x y z]

variable [Infinite Y]

private theorem twoValues (R : R2) [CompleteSpace Y] (tr : Transfer X Y)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x y : Y, x ≠ y → dist x y = a ∨ dist x y = b) :
    (Spectrum Y).Finite ∧ ∀ x y : Y, x ≠ y → a ≤ dist x y ∧ dist x y ≤ 2*a := by
  have lo (x y : Y) (ne : x ≠ y) : a ≤ dist x y := by
    exact (h x y ne).elim (fun e => e.ge) (fun e => hab.trans_eq e.symm)
  by_cases gap : 2*a < b
  · have := largeGap gap hab h
    have : CompactSpace Y := R.ultrametricCase (X := X) tr
    obtain ⟨m, _, c, hc, small⟩ := R.colors Y a ha
    obtain ⟨x, y, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun y => (⟨c y, hc y⟩ : Fin m))
    exact ((lo x y ne).not_gt (small x y (congrArg Fin.val eq))).elim
  refine ⟨((finite_singleton b).insert a).subset ?_, fun x y ne => ⟨lo x y ne, ?_⟩⟩
  · rintro _ ⟨x, y, ne, rfl⟩
    exact h x y ne
  rcases h x y ne with e | e <;> linarith

private theorem makeBand {a : ℝ} (ha : 0 < a) (hf : (Spectrum Y).Finite)
    (bounds : ∀ x y : Y, x ≠ y → a ≤ dist x y ∧ dist x y ≤ 2*a) :
    ∃ s r, Band Y s r := by
  obtain ⟨x, y, ne⟩ := exists_pair_ne Y
  obtain ⟨s, ⟨u, v, uv, hu⟩, least⟩ :=
    Set.exists_min_image (Spectrum Y) id hf ⟨_, x, y, ne, rfl⟩
  have hle : a ≤ s := (bounds u v uv).1.trans_eq hu
  have hs := ha.trans_le hle
  -- Insert the endpoint so a one-distance spectrum also has a gap bound.
  obtain ⟨r, hr, low⟩ := Set.exists_min_image _ id
    ((hf.sep (s < ·)).insert (2*s)) ⟨_, mem_insert _ _⟩
  refine ⟨s, r, hf, hs, ?_, low _ (mem_insert _ _), ⟨u, v, hu⟩, ?_, ?_⟩
  · rcases mem_insert_iff.mp hr with e | h
    · linarith
    exact h.2
  · intro i j ij
    exact ⟨least _ ⟨i, j, ij, rfl⟩, (bounds i j ij).2.trans (by linarith)⟩
  intro i j h
  have ij : i ≠ j := dist_pos.mp (hs.trans h)
  exact low _ (Or.inr ⟨⟨i, j, ij, rfl⟩, h⟩)

private def Admits (Y : Type) [MetricSpace Y] (q : ℝ) : Prop :=
  ∃ (K : Type) (_ : Finite K) (p : Y → K), Surjective p ∧
    ∀ x y, p x = p y → dist x y ≤ q

-- A finite coloring has an attained largest positive within-color distance.
private theorem attainedBound (hf : (Spectrum Y).Finite) {d : ℝ}
    {K : Type} [Finite K] (p : Y → K) (hp : ∀ x y, p x = p y → dist x y < d) :
    ∃ q ∈ Spectrum Y, q < d ∧ Admits Y q := by
  let S : Set ℝ := {z | ∃ x y, x ≠ y ∧ p x = p y ∧ dist x y = z}
  have sub : S ⊆ Spectrum Y := by
    rintro _ ⟨x, y, ne, _, rfl⟩
    exact ⟨x, y, ne, rfl⟩
  obtain ⟨u, v, uv, e⟩ := Finite.exists_ne_map_eq_of_infinite p
  obtain ⟨q, hq, hi⟩ := Set.exists_max_image S id (hf.subset sub) ⟨_, u, v, uv, e, rfl⟩
  obtain ⟨x, y, xy, eq, hxy⟩ := hq
  refine ⟨q, ⟨x, y, xy, hxy⟩, hxy ▸ hp x y eq, range p, inferInstance,
    rangeFactorization p, rangeFactorization_surjective, ?_⟩
  intro i j hij
  by_cases ne : i = j
  · rw [ne, dist_self, ← hxy]
    exact dist_nonneg
  exact hi _ ⟨i, j, ne, congrArg Subtype.val hij, rfl⟩

omit [Infinite Y] in
private theorem approximate (R : R2) (B : Band Y s r)
    {I W : Type} [MetricSpace (I × W)] {t δ : ℝ} (st : s ≤ 2*t) (hd : 0 < δ)
    (l : Y → I) (sl : Surjective l) (bd : ∀ x y, l x = l y → dist x y ≤ 2*t)
    (cap : ∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = t + s)
    (layer : ∃ ν : Y → W, Injective ν ∧
      ∀ i : I, ∀ y w, w ≠ ν y → t-δ ≤ dist (i,ν y) (i,w)) :
    MapAt (I × W) Y (t+δ) := by
  obtain ⟨ν, inj, high⟩ := layer
  obtain ⟨f, sf, lf, apart⟩ := R.highLayer l sl ν inj (t-δ) high
  refine ⟨f, sf, ?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩
  rw [abs_le]
  by_cases e : i = j
  · subst j
    constructor
    · linarith only [hd, cap i u v, dist_nonneg (x := f (i,u)) (y := f (i,v))]
    by_cases same : f (i,u) = f (i,v)
    · rw [same, dist_self]
      linarith only [st, B.pos, hd, dist_nonneg (x := (i,u)) (y := (i,v))]
    linarith only [apart i u v same, bd _ _ ((lf i u).trans (lf i v).symm)]
  have ne : f (i,u) ≠ f (j,v) := fun h =>
    e ((lf i u).symm.trans ((congrArg l h).trans (lf j v)))
  obtain ⟨lo, hi⟩ := B.bounds _ _ ne
  rw [out i j u v e]
  constructor <;> linarith only [st, hd, lo, hi]

private theorem refineColors {I W : Type} [Finite I] [MetricSpace (I × W)]
    (hf : (Spectrum Y).Finite) {t : ℝ} (c : W → ℕ) (fc : (range c).Finite)
    (inside : ∀ i : I, ∀ u v : W, c u = c v → dist (i,u) (i,v) < t)
    (exactMap : MapAt (I × W) Y t) :
    ∃ q ∈ Spectrum Y, q < 2*t ∧ Admits Y q := by
  obtain ⟨f, sf, err⟩ := exactMap
  obtain ⟨g, hg⟩ := sf.hasRightInverse
  have := fc.to_subtype
  let color (z : I × W) : I × range c := (z.1, rangeFactorization c z.2)
  have small : ∀ z w, color z = color w → dist z w < t := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    have ij : i = j := congrArg Prod.fst e
    subst j
    exact inside i u v (congrArg (fun a => a.2.val) e)
  apply attainedBound hf (color ∘ g)
  intro x y eq
  have h := (abs_le.mp (err (g x) (g y))).2
  rw [hg x, hg y] at h
  linarith only [h, small (g x) (g y) eq]

variable [Nonempty X]

-- The equilateral coordinates allow every inter-color length in [s, 2*s].
private theorem improve (R : R2) (lim : LimitLaw) (tr : Transfer X Y) (B : Band Y s r)
    {t : ℝ} (st : s ≤ 2*t) (ts : t < s) (adm : Admits Y (2*t)) :
    ∃ q ∈ Spectrum Y, q < 2*t ∧ Admits Y q := by
  classical
  obtain ⟨K, fk, p, sp, hp⟩ := adm
  have ht : 0 < t := by linarith only [st, B.pos]
  obtain ⟨mk, _, dk⟩ := table R (fun i j : K => if i = j then 0 else s) s B.pos
    (by simp) (fun i j => by simp [eq_comm]) (fun i j h => by simp [h])
    (by
      intro i j k ij jk
      rw [if_neg ij, if_neg jk]
      split <;> linarith only [B.pos])
  obtain ⟨I, W, _, ni, nw, b, c, mz, cz, ax, db, uniq, _, _, fc, cap, inside, out, thick⟩ :=
    R.compactProbe X Y (p (Classical.arbitrary Y)) False t t ht le_rfl
  have inj : Injective b := fun i j e => uniq i j e (isOpen_discrete _)
  have onto : Surjective b := by
    intro k
    simpa only [closure_discrete, Set.mem_range] using db k
  let e := Equiv.ofBijective b ⟨inj, onto⟩
  have : Finite I := Finite.of_injective b inj
  apply refineColors B.finite c fc inside
  apply lim.1 (I × W) Y t s ht ts (fun x y ne => (B.bounds x y ne).1) _ (Or.inl (tr _ ax))
  intro δ hd
  refine approximate R B st hd (e.symm ∘ p) (e.symm.surjective.comp sp)
    (fun x y h => hp x y (e.symm.injective h)) cap ?_ (thick δ hd)
  intro i j u v ne
  rw [out i j u v ne, dk, if_neg (inj.ne ne)]

private theorem noCover (R : R2) (lim : LimitLaw) (tr : Transfer X Y) (B : Band Y s r) :
    ¬ BelowTop Y s := by
  rintro ⟨K, fk, p, hp⟩
  obtain ⟨d, hd, ds, ad⟩ := attainedBound B.finite p hp
  obtain ⟨q, ⟨hq, aq⟩, least⟩ :=
    Set.exists_min_image _ id (B.finite.sep (Admits Y)) ⟨d, hd, ad⟩
  have qd : q ≤ d := least d ⟨hd, ad⟩
  obtain ⟨x, y, ne, eq⟩ := hq
  have sq : s ≤ q := (B.bounds x y ne).1.trans_eq eq
  have half : 2*(q/2) = q := by linarith
  obtain ⟨z, hz, lt, az⟩ := improve R lim tr B (t := q/2)
    (by rwa [half]) (by linarith only [qd, ds]) (by rwa [half])
  exact (least z ⟨hz, az⟩ : q ≤ z).not_gt (lt.trans_eq half)

theorem finiteCase (R : R2) : LimitLaw → FiniteLaw := by
  intro lim X Y _ _ _ _ _ _ tr cases
  obtain ⟨s, r, B⟩ : ∃ s r, Band Y s r := by
    rcases cases with ⟨a, b, ha, hab, h⟩ | ⟨a, ha, hf, h⟩
    · obtain ⟨hf, bd⟩ := twoValues R tr ha hab h
      exact makeBand ha hf bd
    exact makeBand ha hf h
  exact ⟨s, r, B, noCover R lim tr B⟩

end Ghd.Fin
end

section
namespace Ghd.Force

open Ghd OMA.S_mo_434611 Set Function Metric

variable {I X Y : Type} {c u s r T : ℝ} {h : ℕ → ℝ}

private structure Shape (I : Type) [MetricSpace (I ⊕ ℕ)] (c u : ℝ) (h : ℕ → ℝ) : Prop where
  low : ∀ z w : I ⊕ ℕ, z ≠ w → c ≤ dist z w
  high : ∀ z w : I ⊕ ℕ, dist z w ≤ c + u
  aa : ∀ i j : I, i ≠ j → dist (.inl i : I ⊕ ℕ) (.inl j) = c + u
  al : ∀ (i : I) (j : ℕ), dist (.inl i : I ⊕ ℕ) (.inr j) = c + h j
  ll : ∀ i j : ℕ, i ≠ j → dist (.inr i : I ⊕ ℕ) (.inr j) = c

private noncomputable def extra (u : ℝ) (h : ℕ → ℝ) : I ⊕ ℕ → I ⊕ ℕ → ℝ
  | .inl _, .inl _ => u
  | .inl _, .inr j => h j
  | .inr i, .inl _ => h i
  | .inr _, .inr _ => 0

private theorem install (R : R2) (I : Type) (hc : 0 < c) (hu : 0 < u) (le : u ≤ c)
    (hh : ∀ j, 0 < h j ∧ h j ≤ u) :
    ∃ _ : MetricSpace (I ⊕ ℕ), CompleteSpace (I ⊕ ℕ) ∧ Shape I c u h := by
  classical
  let d (z w : I ⊕ ℕ) := if z = w then 0 else c + extra u h z w
  have bounds (z w : I ⊕ ℕ) : 0 ≤ extra u h z w ∧ extra u h z w ≤ u := by
    cases z <;> cases w <;> simp [extra, hu.le, (hh _).1.le, (hh _).2]
  have low (z w) (ne : z ≠ w) : c ≤ d z w := by
    rw [show d z w = _ from if_neg ne]
    exact le_add_of_nonneg_right (bounds z w).1
  have high (z w) : d z w ≤ c + u := by
    unfold d
    split
    · exact (add_pos hc hu).le
    · exact add_le_add le_rfl (bounds z w).2
  have sym (z w) : d z w = d w z := by
    have e : extra u h z w = extra u h w z := by cases z <;> cases w <;> rfl
    simp only [d, e, eq_comm (a := z)]
  have tri (x y z) (xy : x ≠ y) (yz : y ≠ z) : d x z ≤ d x y + d y z :=
    (high x z).trans (add_le_add (low x y xy) (le.trans (low y z yz)))
  obtain ⟨M, complete, hd⟩ := table R d c hc (by simp [d]) sym low tri
  refine ⟨M, complete, ?_, ?_, ?_, ?_, ?_⟩
  · intro z w ne
    rw [hd]
    exact low z w ne
  · intro z w
    rw [hd]
    exact high z w
  · intro i j ne
    simp [hd, d, ne, extra]
  · intro i j
    simp [hd, d, extra]
  · intro i j ne
    simp [hd, d, ne, extra]

-- The sentinel b also handles an empty family of positive distances.
private theorem margin {J : Type} [Finite J] (f : J → ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ u, 0 < u ∧ u ≤ b ∧ ∀ i, 0 < f i → u ≤ f i := by
  let S := insert b (range f ∩ Ioi 0)
  have fin : S.Finite := ((finite_range f).inter_of_left _).insert _
  have mem : b ∈ S := mem_insert _ _
  obtain ⟨u, hu, least⟩ := Set.exists_min_image S id fin ⟨b, mem⟩
  refine ⟨u, ?_, least b mem, fun i hi => least _ (Or.inr ⟨mem_range_self i, hi⟩)⟩
  rcases hu with rfl | hu
  · exact hb
  · exact hu.2

private theorem chooseHeight (I X : Type) [Finite I] [MetricSpace X] (gap : s < r) :
    ∃ u, 0 < u ∧ u ≤ r - s ∧
      (Nonempty (Option I ↪ X) → ∃ g : Option I ↪ X,
        ∀ i j, i ≠ j → u ≤ dist (g i) (g j)) := by
  by_cases ex : Nonempty (Option I ↪ X)
  · obtain ⟨g⟩ := ex
    obtain ⟨u, hu, le, sep⟩ := margin
      (fun p : Option I × Option I => dist (g p.1) (g p.2)) (sub_pos.mpr gap)
    exact ⟨u, hu, le, fun _ => ⟨g, fun i j ne =>
      sep (i,j) (dist_pos.mpr (g.injective.ne ne))⟩⟩
  · exact ⟨r-s, sub_pos.mpr gap, le_rfl, fun e => (ex e).elim⟩

variable [MetricSpace X] [MetricSpace (I ⊕ ℕ)]

-- Each leaf takes all points far enough from every anchor.
private theorem spaced [Finite I] [CompactSpace X] (R : R2) (lim : LimitLaw) (D : Shape I c u h)
    (hc : 0 < c) (bound : ∀ x y : X, dist x y ≤ c)
    (hh : ∀ j, 0 < h j ∧ h j ≤ u) (small : ∀ δ : ℝ, 0 < δ → ∃ j, h j < δ)
    (g : Option I ↪ X) (sep : ∀ i j, i ≠ j → u ≤ dist (g i) (g j)) :
    AchievesDistance X (I ⊕ ℕ) := by
  apply lim.2 X (I ⊕ ℕ) c hc
  · intro e q he
    apply R.packing e q c he
    intro d hd
    exact ⟨Sum.inr, fun i j ne => hd.le.trans (D.ll i j ne).ge⟩
  let rel (x : X) : I ⊕ ℕ → Prop := Sum.elim (fun i => x = g (some i))
    (fun j => ∀ i, h j ≤ dist x (g (some i)))
  have cover (x : X) : ∃ z, rel x z := by
    by_cases hit : ∃ i, x = g (some i)
    · obtain ⟨i, hi⟩ := hit
      exact ⟨.inl i, hi⟩
    obtain ⟨v, hv, _, lo⟩ := margin (fun i => dist x (g (some i))) hc
    obtain ⟨j, hj⟩ := small v hv
    exact ⟨.inr j, fun i => hj.le.trans (lo i (dist_pos.mpr fun e => hit ⟨i,e⟩))⟩
  have onto (z : I ⊕ ℕ) : ∃ x, rel x z := by
    cases z with
    | inl i => exact ⟨g (some i), rfl⟩
    | inr j => exact ⟨g none, fun i => (hh j).2.trans (sep none (some i) (by simp))⟩
  have cost (x y : X) (z w) (hx : rel x z) (hy : rel y w) :
      dist z w ≤ c + dist x y := by
    by_cases e : z = w
    · rw [e, dist_self]
      exact add_nonneg hc.le dist_nonneg
    cases z with
    | inl i =>
      change x = g (some i) at hx
      subst x
      cases w with
      | inl k =>
        change y = g (some k) at hy
        subst y
        rw [D.aa i k (fun eq => e (congrArg Sum.inl eq))]
        exact add_le_add le_rfl (sep _ _ (fun eq => e (congrArg Sum.inl (Option.some.inj eq))))
      | inr j =>
        rw [D.al, dist_comm (g (some i))]
        exact add_le_add le_rfl (hy i)
    | inr j =>
      cases w with
      | inl i =>
        change y = g (some i) at hy
        rw [dist_comm, D.al, hy]
        exact add_le_add le_rfl (hx i)
      | inr k =>
        rw [D.ll j k (fun eq => e (congrArg Sum.inr eq))]
        exact le_add_of_nonneg_right dist_nonneg
  let P := {p : X × (I ⊕ ℕ) // rel p.1 p.2}
  obtain ⟨x, hx⟩ := onto (.inr 0)
  refine ⟨P, ⟨⟨(x, .inr 0), hx⟩⟩, fun p => p.val.1, fun p => p.val.2, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := cover y
    exact ⟨⟨(y,z), hz⟩, rfl⟩
  · intro z
    obtain ⟨y, hy⟩ := onto z
    exact ⟨⟨(y,z), hy⟩, rfl⟩
  · rintro ⟨⟨a,z⟩, ha⟩ ⟨⟨b,w⟩, hb⟩
    exact abs_le.mpr ⟨by dsimp only; linarith only [cost a b z w ha hb],
      (sub_le_self _ dist_nonneg).trans (bound a b)⟩

-- Leaf zero and the anchors form an equilateral copy of Option I.
private theorem crowded [Nonempty X] (R : R2) (lim : LimitLaw) (D : Shape I c u h)
    (hc : 0 < c) (hu : 0 < u) (h0 : h 0 = u) (bound : ∀ x y : X, dist x y ≤ c)
    (no : ¬ Nonempty (Option I ↪ X)) : AchievesDistance X (I ⊕ ℕ) := by
  apply lim.2 X (I ⊕ ℕ) (c+u) (add_pos hc hu)
  · intro e q he
    let _ := e.metric
    choose f hf using (R.near e q he).2
    let b : Option I → I ⊕ ℕ := fun i => i.elim (.inr 0) Sum.inl
    have eq (i j) (ne : i ≠ j) : dist (b i) (b j) = c+u := by
      cases i <;> cases j
      · exact (ne rfl).elim
      · rw [dist_comm]
        exact (D.al _ 0).trans (by rw [h0])
      · exact (D.al _ 0).trans (by rw [h0])
      · exact D.aa _ _ (fun h' => ne (congrArg some h'))
    by_contra! lt
    apply no
    refine ⟨⟨f ∘ b, ?_⟩⟩
    intro i j hij
    change f (b i) = f (b j) at hij
    by_contra ne
    have hq := (R.cross e q _ _ _ _ (hf (b i)) (hf (b j))).2
    rw [eq i j ne, hij, dist_self, zero_add] at hq
    exact lt.asymm hq
  refine ⟨X × (I ⊕ ℕ), inferInstance, Prod.fst, Prod.snd,
    fun x => ⟨(x, .inr 0), rfl⟩, fun z => ⟨(Classical.arbitrary X,z), rfl⟩, ?_⟩
  rintro ⟨x,z⟩ ⟨y,w⟩
  change |dist x y - dist z w| ≤ c+u
  exact abs_le.mpr ⟨by linarith only [D.high z w, dist_nonneg (x := x) (y := y)],
    (sub_le_self _ dist_nonneg).trans ((bound x y).trans (le_add_of_nonneg_right hu.le))⟩

variable [MetricSpace Y]

private theorem approximate (B : Band Y s r) (D : Shape I (T+s) u h)
    (hb : 2*s ≤ T) (hu : u ≤ r-s) (a : I → Y) (v : ℕ ↪ Y)
    (aa : ∀ i j, i ≠ j → s < dist (a i) (a j)) (av : ∀ i j, s < dist (a i) (v j))
    (δ : ℝ) (pos : 0 < δ) (n : ℕ) (hn : h n < δ) : MapAt Y (I ⊕ ℕ) (T+δ) := by
  let q : I ⊕ ℕ → Y := Sum.elim a v
  have far (z w) (ne : z ≠ w) :
      q z ≠ q w ∧ (T+s < dist z w → s < dist (q z) (q w)) := by
    have both (lt : s < dist (q z) (q w)) :=
      And.intro (dist_pos.mp (B.pos.trans lt)) (fun _ : T+s < dist z w => lt)
    cases z with
    | inl i =>
      cases w with
      | inl j => exact both (aa i j (fun e => ne (congrArg Sum.inl e)))
      | inr j => exact both (av i j)
    | inr i =>
      cases w with
      | inl j => exact both ((av j i).trans_eq (dist_comm _ _))
      | inr j =>
        have ij : i ≠ j := fun e => ne (congrArg Sum.inr e)
        exact ⟨v.injective.ne ij, fun lt => ((D.ll i j ij).not_gt lt).elim⟩
  have inj : Injective q := fun z w eq => Classical.byContradiction fun ne => (far z w ne).1 eq
  let f := Function.extend q id (fun _ => Sum.inr n)
  have inv (z) : f (q z) = z := inj.extend_apply _ _ _
  -- Only the default leaf can receive points outside the prescribed injection.
  have late (z : I ⊕ ℕ) : dist (.inr n : I ⊕ ℕ) z ≤ T+s+δ := by
    cases z with
    | inl i =>
      rw [dist_comm, D.al]
      exact add_le_add le_rfl hn.le
    | inr j =>
      by_cases e : n = j
      · rw [e, dist_self]
        linarith only [hb, B.pos, pos]
      rw [D.ll n j e]
      exact le_add_of_nonneg_right pos.le
  have recover (x y : Y) (big : T+s+δ < dist (f x) (f y)) : q (f x) = x := by
    by_cases hit : ∃ z, q z = x
    · obtain ⟨z, rfl⟩ := hit
      rw [inv]
    have eq : f x = .inr n := Function.extend_apply' _ _ _ hit
    rw [eq] at big
    exact (big.not_ge (late _)).elim
  refine ⟨f, fun z => ⟨q z, inv z⟩, ?_⟩
  intro x y
  rw [abs_le]
  constructor
  · by_cases e : x = y
    · rw [e, dist_self, dist_self]
      linarith only [hb, B.pos, pos]
    linarith only [(B.bounds x y e).2, hb, pos, dist_nonneg (x := f x) (y := f y)]
  · by_cases e : f x = f y
    · rw [e, dist_self]
      linarith only [hb, B.pos, pos, dist_nonneg (x := x) (y := y)]
    by_cases big : T+s+δ < dist (f x) (f y)
    · have lt := (far _ _ e).2 ((lt_add_of_pos_right _ pos).trans big)
      rw [recover x y big, recover y x (big.trans_eq (dist_comm _ _))] at lt
      linarith only [B.jump x y lt, D.high (f x) (f y), hu, pos]
    linarith only [not_lt.mp big, (B.bounds x y (ne_of_apply_ne f e)).1]

private theorem decode (D : Shape I (T+s) u h) (hu : 0 < u) (hh : ∀ i, 0 < h i ∧ h i ≤ u)
    (exactMap : MapAt Y (I ⊕ ℕ) T) :
    ∃ l : Y → Option I, Surjective l ∧ ∀ x y, l x ≠ l y → s < dist x y := by
  let k : I ⊕ ℕ → Option I := Sum.elim some (fun _ => none)
  have onto : Surjective k := by
    rintro (_ | i)
    · exact ⟨.inr 0, rfl⟩
    · exact ⟨.inl i, rfl⟩
  have strict (z w) (ne : k z ≠ k w) : T+s < dist z w := by
    cases z with
    | inl i =>
      cases w with
      | inl j =>
        rw [D.aa i j (fun e => ne (congrArg some e))]
        exact lt_add_of_pos_right _ hu
      | inr j =>
        rw [D.al]
        exact lt_add_of_pos_right _ (hh j).1
    | inr i =>
      cases w with
      | inl j =>
        rw [dist_comm, D.al]
        exact lt_add_of_pos_right _ (hh i).1
      | inr j => exact (ne rfl).elim
  obtain ⟨f, sf, cost⟩ := exactMap
  refine ⟨k ∘ f, onto.comp sf, fun x y ne => ?_⟩
  linarith only [strict (f x) (f y) ne, (abs_le.mp (cost x y)).2]

theorem force (R : R2) : LimitLaw → ForceLaw := by
  intro lim X Y _ _ _ _ _ s r B transfer I _ a v aa av
  obtain ⟨L, hL⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  have bound (x y : X) : dist x y ≤ L := hL (mem_univ _) (mem_univ _)
  let T := 2*s + L + 1
  have hb : 2*s ≤ T := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have nn := dist_nonneg.trans (bound x x)
    unfold T
    linarith
  have ht : 0 < T := by linarith only [hb, B.pos]
  have hc : 0 < T+s := add_pos ht B.pos
  have cap (x y : X) : dist x y ≤ T+s := by
    unfold T
    linarith only [bound x y, B.pos]
  obtain ⟨u, hu, le, choice⟩ := chooseHeight I X B.gap
  obtain ⟨h, h0, hh, small⟩ := levels u hu
  obtain ⟨M, complete, D⟩ := install R I hc hu (by linarith only [le, B.top, ht]) hh
  have att : AchievesDistance X (I ⊕ ℕ) := by
    by_cases ex : Nonempty (Option I ↪ X)
    · obtain ⟨g, sep⟩ := choice ex
      exact spaced R lim D hc cap hh small g sep
    exact crowded R lim D hc hu h0 cap ex
  apply decode D hu hh
  apply lim.1 Y (I ⊕ ℕ) T (T+s) ht (lt_add_of_pos_right _ B.pos) D.low _ (Or.inr (transfer _ att))
  intro δ pos
  obtain ⟨n, hn⟩ := small δ pos
  exact approximate B D hb le a v aa av δ pos n hn

end Ghd.Force
end

section
namespace Ghd.Cls

open Ghd OMA.S_mo_434611 Set Function Metric

private theorem fullFiber {B I : Type} [Infinite B] [Finite I] (f : B → I) :
    ∃ i, ∃ e : B ↪ B, ∀ x, f (e x) = i := by
  have h := Cardinal.aleph0_le_mk B
  have hc := Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord h)
  obtain ⟨i, hi⟩ := Cardinal.infinite_pigeonhole f h
    (Cardinal.mk_lt_aleph0.trans_le (Ordinal.aleph0_le_cof_iff.mpr hc))
  obtain ⟨e⟩ := (show Nonempty (B ↪ (f ⁻¹' {i})) from hi.ge)
  exact ⟨i, e.trans (Embedding.subtype _), fun x => (e x).property⟩

variable {Y : Type} [MetricSpace Y] {s r : ℝ}

-- Quot identifies the endpoints of every shortest edge.
private abbrev Components (Y : Type) [MetricSpace Y] (s : ℝ) :=
  Quot (fun x y : Y => dist x y = s)

private def component (s : ℝ) (x : Y) : Components Y s := Quot.mk _ x

private theorem apart (h : Band Y s r) {x y : Y} (hne : component s x ≠ component s y) :
    s < dist x y := by
  have hxy : x ≠ y := fun e => hne (congrArg (component s) e)
  exact lt_of_le_of_ne (h.bounds x y hxy).1 (fun e => hne (Quot.sound e.symm))

private theorem manyComponents [Infinite Y] [Infinite (Components Y s)]
    (h : Band Y s r) : Fan Y s False := by
  obtain ⟨p, hp⟩ := (show Surjective (component (Y := Y) s) from Quot.mk_surjective).hasRightInverse
  obtain ⟨u⟩ := (show Nonempty ((ℕ × Bool) ↪ Components Y s) from
    Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _))
  -- Color two disjoint sequences oppositely and use the color outside the large fiber.
  let color := extend u Prod.snd (fun _ => false)
  obtain ⟨b, v, hv⟩ := fullFiber (fun y : Y => color (component s y))
  let a (i : ℕ) := p (u (i, !b))
  have ha (i) : component s (a i) = u (i, !b) := hp _
  have inj : Injective (component s ∘ a) := by
    intro i j eq
    change component s (a i) = component s (a j) at eq
    rw [ha, ha] at eq
    exact congrArg Prod.fst (u.injective eq)
  refine ⟨⟨a, inj.of_comp⟩, v, fun _ _ hij => apart h (inj.ne hij), ?_, fun hf => hf.elim⟩
  intro i y
  apply apart h
  intro eq
  have hc : color (u (i, !b)) = (!b) :=
    u.injective.extend_apply Prod.snd (fun _ => false) (i, !b)
  exact Bool.not_ne_self b (hc.symm.trans ((congrArg color ((ha i).symm.trans eq)).trans (hv y)))

private theorem fewExceptions [Finite (Components Y s)] (h : Band Y s r)
    (split : SplitAt Y s) (e : Y ↪ Y) (c : Components Y s) (he : ∀ y, component s (e y) = c)
    (x : Y) : {y | s < dist (e x) (e y)}.Finite := by
  classical
  by_contra hinf
  let w := Set.Infinite.natEmbedding {y | s < dist (e x) (e y)} hinf
  let v : ℕ ↪ Y := (w.trans (Embedding.subtype _)).trans e
  obtain ⟨p, hp⟩ := (show Surjective (component (Y := Y) s) from Quot.mk_surjective).hasRightInverse
  let a (i : Components Y s) := if i = c then e x else p i
  have ha (i) : component s (a i) = i := by
    by_cases hi : i = c
    · subst i
      simpa [a] using he x
    · simpa [a, hi] using hp i
  have aa (i j) (hij : i ≠ j) : s < dist (a i) (a j) := by
    apply apart h
    rwa [ha, ha]
  have av (i n) : s < dist (a i) (v n) := by
    by_cases hi : i = c
    · rw [show a i = e x by simp [a, hi]]
      exact (w n).property
    · apply apart h
      rw [ha, show component s (v n) = c from he _]
      exact hi
  -- Every split descends to the components, so it cannot add a color.
  obtain ⟨l, hl, hsep⟩ := split _ a v aa av
  have const : ∀ x y, dist x y = s → l x = l y :=
    fun x y hxy => Classical.byContradiction fun hne => (hsep x y hne).ne' hxy
  let _ := Fintype.ofFinite (Components Y s)
  have bad := Fintype.card_le_of_surjective (Quot.lift l const) ((Quot.surjective_lift const).mpr hl)
  rw [Fintype.card_option] at bad
  exact Nat.not_succ_le_self _ bad

private theorem largeClique [Infinite Y] (h : Band Y s r) (e : Y ↪ Y)
    (few : ∀ x, {y | s < dist (e x) (e y)}.Finite) : NearSet Y s := by
  let R (x y : Y) := dist (e x) (e y) = s
  obtain ⟨M, hM, hmax⟩ := zorn_subset {m : Set Y | m.Pairwise R} fun chain sub hc =>
    ⟨⋃₀ chain, hc.pairwise_sUnion.mpr (fun _ hm => sub hm), fun _ hm => subset_sUnion_of_mem hm⟩
  -- Maximality gives a map to the clique with finite fibers.
  have cover (x : Y) : ∃ m : M, x = m.val ∨ s < dist (e m.val) (e x) := by
    by_contra hn
    have add : (insert x M).Pairwise R := by
      apply (show M.Pairwise R from hM).insert
      intro y hy hxy
      have le := (h.bounds (e y) (e x) (e.injective.ne hxy.symm)).1
      have eq := le.eq_or_lt.resolve_right (fun lt => hn ⟨⟨y, hy⟩, Or.inr lt⟩)
      exact ⟨(dist_comm _ _).trans eq.symm, eq.symm⟩
    have hx : x ∈ M := hmax add (subset_insert x M) (mem_insert x M)
    exact hn ⟨⟨x, hx⟩, Or.inl rfl⟩
  choose f hf using cover
  have size : Cardinal.mk Y ≤ Cardinal.mk M := by
    by_contra! lt
    obtain ⟨m, hm⟩ := Cardinal.exists_infinite_fiber f lt
    apply Set.infinite_coe_iff.mp hm
    refine ((few m.val).insert m.val).subset ?_
    intro x hx
    rw [← show f x = m from hx]
    exact hf x
  obtain ⟨j⟩ := (show Nonempty (Y ↪ M) from size)
  refine ⟨(j.trans (Embedding.subtype _)).trans e, fun x y hxy => ?_⟩
  exact hM (j x).property (j y).property (fun eq => hxy (j.injective (Subtype.ext eq)))

theorem classes : ClassLaw := by
  intro Y _ _ s r h split
  rcases finite_or_infinite (Components Y s) with fin | inf
  · obtain ⟨c, e, he⟩ := fullFiber (component (Y := Y) s)
    exact Or.inl (largeClique h e (fewExceptions h split e c he))
  · exact Or.inr (manyComponents h)

end Ghd.Cls
end

section
namespace Ghd.Match

open Ghd OMA.S_mo_434611 Set Function Metric

variable {Y : Type} [MetricSpace Y] {s r : ℝ}

-- The uncovered vertices of a maximal matching have no shortest edge.
private theorem matching (h : Band Y s r) :
    ∃ (I : Type) (f : I × Bool ↪ Y),
      (∀ i, dist (f (i, false)) (f (i, true)) = s) ∧
      ∀ x y, x ∉ range f → y ∉ range f → x ≠ y → s < dist x y := by
  let P := {p : Bool → Y // dist (p false) (p true) = s}
  let ends (p : P) := range p.val
  obtain ⟨M, hM⟩ := zorn_subset {m : Set P | m.PairwiseDisjoint ends}
    fun c hc chain => ⟨⋃₀ c, (chain.pairwiseDisjoint_sUnion ends).2
      (fun _ hm => hc hm), fun _ hm => subset_sUnion_of_mem hm⟩
  have dis : M.PairwiseDisjoint ends := hM.prop
  let f (z : M × Bool) := z.1.val.val z.2
  have inj : Injective f := by
    rintro ⟨p, i⟩ ⟨q, j⟩ he
    have eq : p = q := Subtype.ext
      (dis.elim_set p.property q.property (p.val.val i) ⟨i, rfl⟩ ⟨j, he.symm⟩)
    subst q
    have hi : Injective p.val.val :=
      Bool.injective_iff.mpr (dist_pos.mp (p.val.property.symm ▸ h.pos))
    exact Prod.ext rfl (hi he)
  refine ⟨M, ⟨f, inj⟩, fun i => i.val.property, ?_⟩
  intro x y hx hy ne
  apply lt_of_le_of_ne (h.bounds x y ne).1
  intro he
  let p : P := ⟨fun b => if b then y else x, he.symm⟩
  have outside : ∀ b, p.val b ∉ range f := by
    intro b
    cases b
    · exact hx
    · exact hy
  have larger : (insert p M).PairwiseDisjoint ends := by
    apply dis.insert
    intro q hq _
    apply disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact outside i ⟨(⟨q, hq⟩, j), hj⟩
  have hp : p ∈ M := hM.2 larger (subset_insert p M) (mem_insert p M)
  exact outside false ⟨(⟨p, hp⟩, false), rfl⟩

variable [Infinite Y] {I : Type}

omit [MetricSpace Y] in
private theorem twoCopies (h : Cardinal.mk Y ≤ Cardinal.mk I) :
    Nonempty ((Y ⊕ Y) ↪ I) := by
  change Cardinal.mk (Y ⊕ Y) ≤ Cardinal.mk I
  rwa [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_mk_eq_self]

-- Only the left copy can receive vertices via the backward injection.
private theorem completePairs (f : I × Bool ↪ Y)
    (hf : ∀ i, dist (f (i, false)) (f (i, true)) = s)
    (h : Cardinal.mk Y ≤ Cardinal.mk I) : Pairs Y s := by
  obtain ⟨a⟩ := twoCopies h
  let j := (a.prodMap (Embedding.refl Bool)).trans f
  let back : Y ↪ (Y ⊕ Y) × Bool := Embedding.inl.trans (Embedding.sectL _ false)
  obtain ⟨e, he, keep⟩ := Embedding.schroeder_bernstein_of_rel j.injective back.injective
    (fun p w => ∀ y, p.1 = Sum.inr y → w = j p)
    (fun _ _ _ => rfl) (fun _ _ hne => nomatch hne)
  refine ⟨Y ⊕ Y, Equiv.ofBijective e he, Embedding.inr, fun y => ?_⟩
  change dist (e (Sum.inr y, false)) (e (Sum.inr y, true)) = s
  rw [keep (Sum.inr y, false) y rfl, keep (Sum.inr y, true) y rfl]
  exact hf (a (Sum.inr y))

private theorem uncoveredFan (f : I × Bool ↪ Y)
    (hf : ∀ x y, x ∉ range f → y ∉ range f → x ≠ y → s < dist x y)
    (h : Cardinal.mk I < Cardinal.mk Y) : Fan Y s True := by
  have small : Cardinal.mk (range f) < Cardinal.mk Y := by
    refine Cardinal.mk_range_le.trans_lt ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_mk Y) h
      (Cardinal.mk_lt_aleph0.trans_le (Cardinal.aleph0_le_mk Y))
  obtain ⟨a⟩ := twoCopies (Cardinal.mk_compl_of_infinite (range f) small).symm.le
  let v : (Y ⊕ Y) ↪ Y := a.trans (Embedding.subtype _)
  have far : ∀ i j, i ≠ j → s < dist (v i) (v j) :=
    fun i j ne => hf _ _ (a i).property (a j).property (v.injective.ne ne)
  let n := Infinite.natEmbedding Y
  exact ⟨n.trans (Embedding.inl.trans v), Embedding.inr.trans v,
    fun _ _ ne => far _ _ (Sum.inl_injective.ne (n.injective.ne ne)),
    fun _ _ => far _ _ (fun e => nomatch e),
    fun _ _ _ ne => far _ _ (Sum.inr_injective.ne ne)⟩

theorem pairs : MatchLaw := by
  intro Y _ _ s r h
  obtain ⟨I, f, hf, hu⟩ := matching h
  rcases lt_or_ge (Cardinal.mk I) (Cardinal.mk Y) with small | large
  · exact Or.inr (uncoveredFan f hu small)
  · exact Or.inl (completePairs f hf large)

end Ghd.Match
end

section
namespace Ghd.Low

open Ghd OMA.S_mo_434611 Set Function Metric

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X]
  [Infinite Y] {s r c : ℝ} {m : ℕ}

/-- The table d specifies only off-diagonal entries. -/
private def Test (Y : Type) [MetricSpace Y] (s c : ℝ) (m : ℕ) : Prop :=
  ∀ (Z : Type) [Nonempty Z] (d : Z → Z → ℝ) (k : Z → Fin m),
    (∀ x y, d x y = d y x) →
    (∀ x y, s/2 < d x y ∧ d x y ≤ c) →
    (∀ x y z, d x z ≤ d x y + d y z) →
    Surjective k → (∀ x y, k x ≠ k y → d x y = c) →
    (∀ b < c, ∃ z : ℕ ↪ Z, ∀ i j, i ≠ j → b ≤ d (z i) (z j)) →
    (∀ δ : ℝ, 0 < δ → ∃ f : Z ≃ Y,
      ∀ x y, x ≠ y → |dist (f x) (f y) - d x y| ≤ s/2 + δ) →
    ∃ f : Z ≃ Y, ∀ x y, x ≠ y → dist (f x) (f y) ≤ d x y + s/2

private theorem test (R : R2) (lim : LimitLaw) (cap : CapLaw)
    (B : Band Y s r) (tr : Transfer X Y) (hc : 0 < c) :
    ∃ m, 0 < m ∧ Test Y s c m := by
  classical
  obtain ⟨m, hm, l, hl, small⟩ := R.colors X c hc
  refine ⟨m, hm, ?_⟩
  intro Z _ d k sym bd tri sk cross pack approx
  have ht : 0 < s/2 := half_pos B.pos
  obtain ⟨M, complete, hd⟩ := table R (fun x y => if x = y then 0 else d x y) _ ht
    (by simp) (by
      intro x y
      by_cases h : x = y
      · subst y; rfl
      · rw [if_neg h, if_neg (Ne.symm h), sym])
    (fun x y h => by rw [if_neg h]; exact (bd x y).1.le) (by
      intro x y z h g
      rw [if_neg h, if_neg g]
      split
      · linarith [(bd x y).1, (bd y z).1]
      · exact tri x y z)
  have upper (x y : Z) : dist x y ≤ c := by
    rw [hd]
    split
    · exact hc.le
    · exact (bd x y).2
  have att : AchievesDistance Y Z := by
    apply tr
    refine cap X Z c c hc le_rfl upper ?_ ?_ m (fun x => ⟨l x, hl x⟩)
      (fun x y h => (small x y (congrArg Fin.val h)).le) ?_
    · intro b hb
      obtain ⟨z, hz⟩ := pack b hb
      exact ⟨z, fun i j h => by rw [hd, if_neg (z.injective.ne h)]; exact hz i j h⟩
    · intro ε hε
      exact ⟨Classical.arbitrary Z, fun w => (upper _ w).trans (le_add_of_nonneg_right hε.le)⟩
    · refine ⟨fun z => some (k z), fun i => (sk i).imp fun _ h => congrArg some h, ?_,
        fun _ _ _ _ h => by cases h⟩
      rintro z w i j h g hij
      have ne : k z ≠ k w := by rwa [Option.some.inj h, Option.some.inj g]
      rw [hd, if_neg (ne_of_apply_ne k ne), cross z w ne]
  have maps : ∀ δ : ℝ, 0 < δ → MapAt Z Y (s/2 + δ) := by
    intro δ hδ
    obtain ⟨f, hf⟩ := approx δ hδ
    refine ⟨f, f.surjective, fun x y => ?_⟩
    by_cases h : x = y
    · subst y
      simpa using (add_pos ht hδ).le
    rw [hd, if_neg h]
    exact hf x y h
  obtain ⟨f, sf, hf⟩ := lim.1 Z Y _ s ht (half_lt_self B.pos)
    (fun x y h => (B.bounds x y h).1) maps (.inl att)
  have inj : Injective f := by
    intro x y he
    by_contra h
    have lo := (abs_le.mp (hf x y)).1
    rw [he, dist_self, hd, if_neg h] at lo
    linarith [(bd x y).1]
  refine ⟨Equiv.ofBijective f ⟨inj, sf⟩, fun x y h => ?_⟩
  have hi := (abs_le.mp (hf x y)).2
  rw [hd, if_neg h] at hi
  exact (sub_le_iff_le_add'.mp hi)

private def color (hm : 0 < m) (n : ℕ) : Fin m := ⟨n % m, Nat.mod_lt _ hm⟩

private theorem hit (hm : 0 < m) (i : Fin m) : color hm i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem nearCase (B : Band Y s r) (hc : c = s + s/2) (hm : 0 < m)
    (T : Test Y s c m) : NearSet Y s → BelowTop Y s := by
  classical
  rintro ⟨v, hv⟩
  obtain ⟨h, _, bh, tiny⟩ := levels _ (half_pos (sub_pos.mpr B.gap))
  let k (x : ℕ × Y) := color hm x.1
  let d (x y : ℕ × Y) := if k x = k y then c - min (h x.1) (h y.1) else c
  have bd (x y) : s ≤ d x y ∧ d x y ≤ c := by
    dsimp only [d]
    split
    · have hp := lt_min (bh x.1).1 (bh y.1).1
      have hu := (min_le_left (h x.1) (h y.1)).trans (bh x.1).2
      constructor <;> linarith [B.top]
    · exact ⟨by linarith [B.pos], le_rfl⟩
  have maps (δ : ℝ) (hδ : 0 < δ) : ∃ f : (ℕ × Y) ≃ Y,
      ∀ x y, x ≠ y → |dist (f x) (f y) - d x y| ≤ s/2 + δ := by
    obtain ⟨n, hn⟩ := tiny δ hδ
    obtain ⟨f, hf⟩ := slide (Embedding.refl Y) v n
    refine ⟨f, ?_⟩
    rintro ⟨i,x⟩ ⟨j,y⟩ ne
    have nij := f.injective.ne ne
    obtain ⟨lo, hi⟩ := B.bounds _ _ nij
    refine abs_le.mpr ⟨by linarith [(bd (i,x) (j,y)).2], ?_⟩
    by_cases hn' : i = n ∨ j = n
    · have hmin : min (h i) (h j) < δ := by
        rcases hn' with rfl | rfl
        · exact lt_of_le_of_lt (min_le_left _ _) hn
        · exact lt_of_le_of_lt (min_le_right _ _) hn
      dsimp only [d]
      split <;> linarith
    · obtain ⟨p, hp⟩ := hf i x (fun e => hn' (.inl e))
      obtain ⟨q, hq⟩ := hf j y (fun e => hn' (.inr e))
      have e : dist (f (i,x)) (f (j,y)) = s := by
        rw [hp, hq]
        exact hv p q (fun h => nij (hp.trans ((congrArg v h).trans hq.symm)))
      linarith [(bd (i,x) (j,y)).1, B.pos]
  have pack (b : ℝ) (hb : b < c) : ∃ z : ℕ ↪ (ℕ × Y), ∀ i j, i ≠ j → b ≤ d (z i) (z j) := by
    obtain ⟨n, hn⟩ := tiny _ (sub_pos.mpr hb)
    let a := Infinite.natEmbedding Y
    refine ⟨⟨fun i => (n, a i), fun _ _ e => a.injective (congrArg Prod.snd e)⟩, ?_⟩
    intro i j _
    change b ≤ d (n, a i) (n, a j)
    simp [d, k]
    linarith
  obtain ⟨f, hf⟩ := T _ d k (by
      intro x y
      by_cases h : k x = k y
      · simp [d, h, min_comm]
      · simp [d, h, Ne.symm h])
    (fun x y => ⟨(half_lt_self B.pos).trans_le (bd x y).1, (bd x y).2⟩)
    (fun x y z => by linarith [(bd x z).2, (bd x y).1, (bd y z).1, B.pos])
    (fun i => ⟨(i.val, Classical.arbitrary Y), hit hm i⟩)
    (fun _ _ h => if_neg h) pack maps
  refine ⟨Fin m, inferInstance, k ∘ f.symm, ?_⟩
  intro x y
  obtain ⟨p, rfl⟩ := f.surjective x
  obtain ⟨q, rfl⟩ := f.surjective y
  simp only [comp_apply, Equiv.symm_apply_apply]
  intro e
  by_cases ne : p = q
  · rw [ne, dist_self]
    linarith [B.pos]
  have hi := hf p q ne
  rw [show d p q = c - min (h p.1) (h q.1) from if_pos e] at hi
  linarith [lt_min (bh p.1).1 (bh q.1).1]

omit [Infinite Y] in
private theorem ends {I : Type} (e : I × Bool ≃ Y) (i : I) {b b' : Bool} (ne : b ≠ b') :
    dist (e (i,b)) (e (i,b')) = dist (e (i,false)) (e (i,true)) := by
  cases b <;> cases b'
  · exact (ne rfl).elim
  · rfl
  · exact dist_comm _ _
  · exact (ne rfl).elim

-- Only distances inside a two-point block restrict the approximate maps.
private theorem pairTest (B : Band Y s r) (hc : c = s + s/2) (hm : 0 < m)
    (T : Test Y s c m) (L : ℕ → ℝ) (bl : ∀ n, s/2 < L n ∧ L n ≤ c)
    (maps : ∀ δ : ℝ, 0 < δ → ∃ f : (ℕ × Y) × Bool ≃ Y,
      ∀ i, dist (f (i,false)) (f (i,true)) ≤ L i.1 + s/2 + δ) :
    ∃ f : (ℕ × Y) × Bool ≃ Y, ∀ i, dist (f (i,false)) (f (i,true)) ≤ L i.1 + s/2 := by
  classical
  let d (x y : (ℕ × Y) × Bool) := if x.1 = y.1 then L x.1.1 else c
  let k (x : (ℕ × Y) × Bool) := color hm x.1.1
  have bd (x y) : s/2 < d x y ∧ d x y ≤ c := by
    dsimp only [d]
    split
    · exact bl _
    · exact ⟨by linarith [B.pos], le_rfl⟩
  have tri (x y z) : d x z ≤ d x y + d y z := by
    have lo (u v) : 0 < d u v := (half_pos B.pos).trans (bd u v).1
    by_cases a : x.1 = y.1
    · have e : d x z = d y z := by simp only [d, a]
      rw [e]
      exact le_add_of_nonneg_left (lo _ _).le
    · rw [show d x y = c from if_neg a]
      exact (bd x z).2.trans (le_add_of_nonneg_right (lo _ _).le)
  have approx (δ : ℝ) (hδ : 0 < δ) : ∃ f : (ℕ × Y) × Bool ≃ Y,
      ∀ x y, x ≠ y → |dist (f x) (f y) - d x y| ≤ s/2 + δ := by
    obtain ⟨f, hf⟩ := maps δ hδ
    refine ⟨f, ?_⟩
    rintro ⟨i,b⟩ ⟨j,b'⟩ ne
    obtain ⟨lo, hi⟩ := B.bounds _ _ (f.injective.ne ne)
    refine abs_le.mpr ⟨by linarith [(bd (i,b) (j,b')).2], ?_⟩
    by_cases a : i = j
    · subst j
      have h : b ≠ b' := fun e => ne (congrArg (Prod.mk i) e)
      rw [ends f i h, show d (i,b) (i,b') = L i.1 from if_pos rfl]
      linarith [hf i]
    · rw [show d (i,b) (j,b') = c from if_neg a]
      linarith
  let y := Classical.arbitrary Y
  obtain ⟨f, hf⟩ := T _ d k (by
      intro x y
      by_cases a : x.1 = y.1
      · simp [d, a]
      · simp [d, a, Ne.symm a]) bd tri
    (fun i => ⟨((i.val,y),false), hit hm i⟩)
    (fun x z h => if_neg (fun a : x.1 = z.1 => h (congrArg (fun i : ℕ × Y => color hm i.1) a)))
    (by
      intro b hb
      let v := Infinite.natEmbedding Y
      refine ⟨⟨fun i => ((0,v i),false), fun _ _ h =>
        v.injective (congrArg (fun x : (ℕ × Y) × Bool => x.1.2) h)⟩, ?_⟩
      intro i j h
      change b ≤ d ((0,v i),false) ((0,v j),false)
      simp [d, v.injective.ne h, hb.le]) approx
  exact ⟨f, fun i => by simpa [d] using hf (i,false) (i,true) (by simp)⟩

-- Reserve strip zero for shortest pairs and decrease the maximum on all strips.
private theorem improve (B : Band Y s r) (hc : c = s + s/2) (hm : 0 < m)
    (T : Test Y s c m) {I : Type} (e : I × Bool ≃ Y) (a : Y ↪ I)
    (ha : ∀ y, dist (e (a y,false)) (e (a y,true)) = s)
    {q : ℝ} (rq : r ≤ q) (qt : q ≤ 2*s)
    (he : ∀ i, dist (e (i,false)) (e (i,true)) ≤ q) :
    ∃ (f : (ℕ × Y) × Bool ≃ Y) (v : Y ↪ ℕ × Y),
      (∀ y, dist (f (v y,false)) (f (v y,true)) = s) ∧
      ∀ i, dist (f (i,false)) (f (i,true)) < q := by
  have hu := half_pos (sub_pos.mpr B.gap)
  obtain ⟨h, h0, bh, tiny⟩ := levels _ hu
  let L (n : ℕ) := (if n = 0 then r else q) - s/2 - h n
  have bl (n) : s/2 < L n ∧ L n ≤ c := by
    obtain ⟨hp, hm'⟩ := bh n
    dsimp only [L]
    split <;> constructor <;> linarith
  have maps (δ : ℝ) (hδ : 0 < δ) : ∃ f : (ℕ × Y) × Bool ≃ Y,
      ∀ i, dist (f (i,false)) (f (i,true)) ≤ L i.1 + s/2 + δ := by
    obtain ⟨n, hn⟩ := tiny _ (lt_min hδ hu)
    obtain ⟨small, nz⟩ := lt_min_iff.mp hn
    have ne : n ≠ 0 := fun e => nz.ne ((congrArg h e).trans h0)
    let b : I ↪ Y := ⟨fun i => e (i,false), fun _ _ eq => congrArg Prod.fst (e.injective eq)⟩
    obtain ⟨g, hg⟩ := slide b a n
    refine ⟨(Equiv.prodCongr g (Equiv.refl Bool)).trans e, ?_⟩
    rintro ⟨i,y⟩
    change dist (e (g (i,y),false)) (e (g (i,y),true)) ≤ L i + s/2 + δ
    by_cases eq : i = n
    · subst i
      dsimp only [L]
      rw [if_neg ne]
      linarith [he (g (n,y))]
    · obtain ⟨z, hz⟩ := hg i y eq
      rw [hz, ha]
      linarith [(bl i).1]
  obtain ⟨f, hf⟩ := pairTest B hc hm T L bl maps
  refine ⟨f, ⟨fun y => (0,y), fun _ _ h => congrArg Prod.snd h⟩, ?_, ?_⟩
  · intro y
    have lo := (B.bounds _ _ (f.injective.ne
      (show ((0,y),false) ≠ ((0,y),true) by simp))).1
    change dist (f ((0,y),false)) (f ((0,y),true)) = s
    apply lo.antisymm'
    by_contra! hgt
    have hi := hf (0,y)
    simp [L] at hi
    linarith [B.jump _ _ hgt, (bh 0).1]
  · intro i
    have hi := hf i
    dsimp only [L] at hi
    split at hi <;> linarith [(bh i.1).1]

private theorem pairCase (B : Band Y s r) (hc : c = s + s/2) (hm : 0 < m)
    (T : Test Y s c m) : Pairs Y s → Neighbors Y s := by
  let S := {q ∈ Spectrum Y | ∃ (I : Type) (e : I × Bool ≃ Y) (a : Y ↪ I),
    (∀ y, dist (e (a y,false)) (e (a y,true)) = s) ∧
    ∀ i, dist (e (i,false)) (e (i,true)) ≤ q}
  have maximum {I : Type} (e : I × Bool ≃ Y) (a : Y ↪ I)
      (ha : ∀ y, dist (e (a y,false)) (e (a y,true)) = s) :
      ∃ i, dist (e (i,false)) (e (i,true)) ∈ S := by
    let d (i : I) := dist (e (i,false)) (e (i,true))
    have sub : range d ⊆ Spectrum Y := by
      rintro _ ⟨i,rfl⟩
      exact ⟨_, _, e.injective.ne (show (i,false) ≠ (i,true) by simp), rfl⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.exists_max_image (range d) id (B.finite.subset sub)
      ⟨_, mem_range_self (a (Classical.arbitrary Y))⟩
    exact ⟨i, sub (mem_range_self i), I, e, a, ha, fun j => hi _ (mem_range_self j)⟩
  rintro ⟨J, g, v, hv⟩
  obtain ⟨j, hj⟩ := maximum g v hv
  obtain ⟨q, ⟨⟨x,y,ne,eq⟩, I,e,a,ha,he⟩, least⟩ :=
    Set.exists_min_image S id (B.finite.subset (fun _ h => h.1)) ⟨_, hj⟩
  subst q
  by_cases h : s < dist x y
  · obtain ⟨f, w, hw, hf⟩ := improve B hc hm T e a ha (B.jump x y h) (B.bounds x y ne).2 he
    obtain ⟨i, hi⟩ := maximum f w hw
    exact ((hf i).not_ge (least _ hi)).elim
  intro z
  obtain ⟨⟨i,b⟩, rfl⟩ := e.surjective z
  have hs := ((he i).trans (le_of_not_gt h)).antisymm
    (B.bounds _ _ (e.injective.ne (show (i,false) ≠ (i,true) by simp))).1
  cases b
  · exact ⟨_, hs⟩
  · exact ⟨_, (dist_comm _ _).trans hs⟩

theorem low (R : R2) : LimitLaw → CapLaw → LowLaw := by
  intro lim cap X Y _ _ _ _ _ s r B tr
  obtain ⟨m, hm, T⟩ := test R lim cap B tr (add_pos B.pos (half_pos B.pos))
  exact ⟨nearCase B rfl hm T, pairCase B rfl hm T⟩

end Ghd.Low
end

section
namespace Ghd.High

open Ghd OMA.S_mo_434611 Set Function Metric

private abbrev Label (Y : Type) := ℕ ⊕ (ℕ × Y)

variable {Y : Type} {s r c u : ℝ} {h : ℕ → ℝ} {full : Prop} [Decidable full]

private noncomputable def bump (full : Prop) [Decidable full] (u : ℝ) (h : ℕ → ℝ) :
    Label Y → Label Y → ℝ
  | .inl _, .inl _ => u
  | .inl _, .inr p => h p.1
  | .inr p, .inl _ => h p.1
  | .inr p, .inr q => if full then min (h p.1) (h q.1) else 0

private theorem probe (R : R2) (Y : Type) (full : Prop) [Decidable full]
    (hc : 0 < c) (hu : 0 < u) (hu' : u ≤ c) (hh : ∀ i, 0 < h i ∧ h i ≤ u) :
    ∃ _ : MetricSpace (Label Y), CompleteSpace (Label Y) ∧
      (∀ z w : Label Y, z ≠ w → dist z w = c + bump full u h z w) ∧
      (∀ z w : Label Y, z ≠ w → c ≤ dist z w) ∧
      ∀ z w : Label Y, dist z w ≤ c + u := by
  classical
  have bounds (z w : Label Y) : 0 ≤ bump full u h z w ∧ bump full u h z w ≤ u := by
    cases z <;> cases w <;> simp only [bump]
    · exact ⟨hu.le, le_rfl⟩
    · exact ⟨(hh _).1.le, (hh _).2⟩
    · exact ⟨(hh _).1.le, (hh _).2⟩
    · split
      · exact ⟨le_min (hh _).1.le (hh _).1.le, (min_le_left _ _).trans (hh _).2⟩
      · exact ⟨le_rfl, hu.le⟩
  let d (z w : Label Y) := if z = w then 0 else c + bump full u h z w
  have low (z w) (ne : z ≠ w) : c ≤ d z w := by
    simp only [d, if_neg ne]
    exact le_add_of_nonneg_right (bounds z w).1
  have top (z w) : d z w ≤ c + u := by
    unfold d
    split
    · exact (add_pos hc hu).le
    · exact add_le_add le_rfl (bounds z w).2
  have sym (z w) : d z w = d w z := by
    have eq : bump full u h z w = bump full u h w z := by
      cases z <;> cases w <;> simp [bump, min_comm]
    simp only [d, eq, eq_comm (a := z) (b := w)]
  obtain ⟨M, complete, hd⟩ := table R d c hc (by simp [d]) sym low
    (fun z w x zw wx => (top z x).trans (add_le_add (low z w zw) (hu'.trans (low w x wx))))
  refine ⟨M, complete, ?_, ?_, ?_⟩
  · intro z w ne
    rw [hd]; exact if_neg ne
  · intro z w ne
    rw [hd]; exact low z w ne
  · intro z w
    rw [hd]; exact top z w

-- The anchors give both the packing and the colors. Low leaves control eccentricity.
private theorem compareX (R : R2) (cap : CapLaw) (X : Type)
    [MetricSpace X] [CompactSpace X] [Nonempty X] [Nonempty Y] [MetricSpace (Label Y)]
    (hc : 0 < c) (hu : 0 < u) (small : ∀ δ : ℝ, 0 < δ → ∃ n, h n < δ)
    (hd : ∀ z w : Label Y, z ≠ w → dist z w = c + bump full u h z w)
    (low : ∀ z w : Label Y, z ≠ w → c ≤ dist z w)
    (top : ∀ z w : Label Y, dist z w ≤ c + u) : AchievesDistance X (Label Y) := by
  obtain ⟨m, _, l, hl, same⟩ := R.colors X (c + u) (add_pos hc hu)
  have anchors (i j : ℕ) (ne : i ≠ j) :
      dist (Sum.inl i : Label Y) (.inl j) = c + u :=
    hd _ _ (fun e => ne (Sum.inl.inj e))
  refine cap X (Label Y) c (c + u) hc (le_add_of_nonneg_right hu.le) top
    (fun d lt => ⟨Sum.inl, fun i j ne => lt.le.trans (anchors i j ne).ge⟩) ?_
    m (fun x => ⟨l x, hl x⟩) (fun x y e => (same x y (congrArg Fin.val e)).le) ?_
  · intro ε he
    obtain ⟨n, hn⟩ := small ε he
    obtain ⟨y⟩ := ‹Nonempty Y›
    refine ⟨.inr (n,y), fun w => ?_⟩
    by_cases e : (Sum.inr (n,y) : Label Y) = w
    · rw [e, dist_self]; exact (add_pos hc he).le
    rw [hd _ _ e]
    apply add_le_add le_rfl
    cases w with
    | inl => exact hn.le
    | inr p =>
      change (if full then min (h n) (h p.1) else 0) ≤ ε
      split
      · exact (min_le_left _ _).trans hn.le
      · exact he.le
  · let k : Label Y → Option (Fin m) := Sum.elim
      (fun i => if hi : i < m then some ⟨i,hi⟩ else none) (fun _ => none)
    have used (z : Label Y) (i : Fin m) (hz : k z = some i) : z = .inl i.val := by
      cases z with
      | inl j =>
        simp only [k, Sum.elim_inl] at hz
        split at hz
        · rw [← Option.some.inj hz]
        · contradiction
      | inr => simp [k] at hz
    refine ⟨k, fun i => ⟨.inl i.val, by simp [k, i.isLt]⟩, ?_, ?_⟩
    · intro z w i j hz hw ne
      rw [used z i hz, used w j hw]
      exact anchors _ _ (fun e => ne (Fin.ext e))
    · intro z w i hz hw
      exact low _ _ (fun e => by rw [e, hw] at hz; contradiction)

variable [MetricSpace Y] [MetricSpace (Label Y)]

-- Only one strip may leave the range of v. Its height is below the error budget.
private theorem approximate [Infinite Y] (B : Band Y s r) (fan : Fan Y s full)
    (hu : u ≤ r - s) (small : ∀ δ : ℝ, 0 < δ → ∃ n, h n < δ)
    (hd : ∀ z w : Label Y, z ≠ w → dist z w = s + s/2 + bump full u h z w)
    (low : ∀ z w : Label Y, z ≠ w → s + s/2 ≤ dist z w)
    (top : ∀ z w : Label Y, dist z w ≤ s + s/2 + u)
    (δ : ℝ) (hδ : 0 < δ) : MapAt (Label Y) Y (s/2 + δ) := by
  classical
  obtain ⟨a, v, aa, av, vv⟩ := fan
  obtain ⟨n, hn⟩ := small δ hδ
  have outside (y) : v y ∈ (range a)ᶜ := by
    rintro ⟨i, e⟩
    have lt := B.pos.trans (av i y)
    rw [e, dist_self] at lt
    exact lt_irrefl _ lt
  obtain ⟨b, hb⟩ := slide (Embedding.subtype (· ∈ (range a)ᶜ))
    (Embedding.codRestrict _ v outside) n
  let f : Label Y ≃ Y := (Equiv.sumCongr (Equiv.ofInjective a a.injective) b).trans
    (Equiv.Set.sumCompl (range a))
  have leaf (p : ℕ × Y) (hp : δ < h p.1) : ∃ y, f (.inr p) = v y := by
    obtain ⟨y, hy⟩ := hb p.1 p.2 (fun e => by rw [e] at hp; exact hn.asymm hp)
    exact ⟨y, congrArg Subtype.val hy⟩
  refine ⟨f, f.surjective, fun z w => ?_⟩
  have hs := B.pos
  by_cases eq : z = w
  · simp only [eq, dist_self, sub_zero, abs_zero]; linarith
  obtain ⟨lo, hi⟩ := B.bounds _ _ (f.injective.ne eq)
  refine abs_le.mpr ⟨?_, by linarith only [hi, low z w eq, hδ]⟩
  by_cases smallPair : bump full u h z w ≤ δ
  · linarith only [hd z w eq, smallPair, lo]
  have far : s < dist (f z) (f w) := by
    have big := lt_of_not_ge smallPair
    rcases z with i | p <;> rcases w with j | q
    · exact aa _ _ (fun e => eq (congrArg Sum.inl e))
    · obtain ⟨y, ey⟩ := leaf q big
      rw [ey]; exact av _ y
    · obtain ⟨y, ey⟩ := leaf p big
      rw [ey, dist_comm]; exact av _ y
    · simp only [bump] at big
      split at big
      · rename_i hf
        obtain ⟨x, ex⟩ := leaf p (lt_min_iff.mp big).1
        obtain ⟨y, ey⟩ := leaf q (lt_min_iff.mp big).2
        rw [ex, ey]
        exact vv hf x y (fun e => eq (f.injective (ex.trans ((congrArg v e).trans ey.symm))))
      · exact (hδ.asymm big).elim
  linarith only [top z w, B.jump _ _ far, hu, hδ]

theorem high (R : R2) : LimitLaw → CapLaw → HighLaw := by
  intro lim cap X Y _ _ _ _ _ s r B tr full fan either
  classical
  have hs := B.pos
  have hu : 0 < (r-s)/2 := by linarith only [B.gap]
  have hc : 0 < s + s/2 := by linarith
  obtain ⟨h, _, hh, small⟩ := levels _ hu
  obtain ⟨M, complete, hd, low, top⟩ := probe R Y full hc hu (by linarith only [hs, B.top]) hh
  have att := tr (Label Y) (compareX R cap X hc hu small hd low top)
  obtain ⟨f, onto, err⟩ := lim.1 (Label Y) Y (s/2) s (by linarith) (by linarith)
    (fun x y ne => (B.bounds x y ne).1)
    (approximate B fan (by linarith only [B.gap]) small hd low top) (Or.inl att)
  -- A shortest pair cannot lift to a pair with positive perturbation.
  have short (z w : Label Y) (e : dist (f z) (f w) = s) : bump full ((r-s)/2) h z w ≤ 0 := by
    have ne : z ≠ w := by rintro rfl; rw [dist_self] at e; exact hs.ne e
    linarith only [e, hd z w ne, (abs_le.mp (err z w)).1]
  rcases either with hf | neighbors
  · obtain ⟨x,y,e⟩ := B.hit
    obtain ⟨z,rfl⟩ := onto x
    obtain ⟨w,rfl⟩ := onto y
    apply (short z w e).not_gt
    cases z <;> cases w <;> simp only [bump, if_pos hf]
    · exact hu
    · exact (hh _).1
    · exact (hh _).1
    · exact lt_min (hh _).1 (hh _).1
  · obtain ⟨y,e⟩ := neighbors (f (.inl 0))
    obtain ⟨w,rfl⟩ := onto y
    apply (short _ w e).not_gt
    cases w with
    | inl => exact hu
    | inr p => exact (hh p.1).1

end Ghd.High
end

open Ghd.GapProbe in
private theorem Ghd.reused : Ghd.R2 :=
  ⟨@upperDense, @near, @cross, @optimalLimit, @colors, @packing, @emptyAttains, @uniformlyDiscrete, @makeBlock,
    @compactProbe, @highLayer, @atInfinity, @ultrametricCase⟩

/-- Let X be compact, and let Y be complete and attain its Gromov-Hausdorff distance to every complete space to which X attains its distance.
Then Y is compact if its metric is a positive multiple of the path metric of a connected graph that is locally finite, or a tree of infinite
diameter, or if Y has at most two positive distances, or finitely many positive distances that all lie in [s, 2s] for some s > 0. -/
theorem OMA.solution : OMA.R_mo_434611_R3.H1 :=
  Ghd.target (Ghd.Limit.limit Ghd.reused) (Ghd.Edge.edge Ghd.reused) Ghd.Graph.graph (Ghd.Cap.cap Ghd.reused)
    (Ghd.Fin.finiteCase Ghd.reused) (Ghd.Force.force Ghd.reused) Ghd.Cls.classes Ghd.Match.pairs
    (Ghd.Low.low Ghd.reused) (Ghd.High.high Ghd.reused)
