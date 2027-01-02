import OMAReductions.R_arxiv_2611_16672_c2_R2

-- Credit: @Qwert-ly

/-!
# From single-face flattening to smooth barycentric coordinates

Compose a finite family of changes of variables. For each closed face one
factor makes the distance to that face vanish to every order. Lipschitz
bounds propagate this estimate through the other factors in either order.
The maps need only be bijective separately on each simplex.

Extend each coordinate affinely on each simplex before pulling it back.
On a common face the two affine functions agree, so after the pullback
their difference is flat there. An affine separator gives a quantitative
distance estimate by moving the weights of the other vertices to a common
vertex. This permits a scalar cutoff on a pair of compact sets. Repeated
cutoffs correct a new simplex while keeping every previous jet unchanged.
Only the change of variables on the complex needs a definable graph.
-/

namespace OMA.R_arxiv_2611_16672_c2_R2_H2_R1

open Set Filter
open scoped Topology ContDiff Classical
open OMA.S_arxiv_2611_16672_c2
open Geometry.SimplicialComplex

section

variable {n : ℕ} {K : OMA.S_arxiv_2611_16672_c2.Complex n}
variable {s t : Finset (Space n)} {F G : Space n → Space n}

private lemma compactHull (s : Finset (Space n)) : IsCompact (hull s) :=
  s.finite_toSet.isCompact_convexHull ℝ

private lemma inHull {x : Space n} (hx : x ∈ hull s) :
    ∃ w : Space n → ℝ, (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧ ∑ i ∈ s, w i • i = x := by
  unfold hull at hx
  exact Finset.mem_convexHull'.mp hx

private lemma meetHull (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    hull s ∩ hull t = hull (s ∩ t) := by
  unfold hull
  rw [Finset.coe_inter, convexHull_inter_convexHull hs ht]

private lemma meetFace (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : (hull s ∩ hull t).Nonempty) : s ∩ t ∈ K.faces := by
  rw [meetHull hs ht] at h
  apply K.down_closed hs Finset.inter_subset_left
  exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp h)

-- Bijectivity on an intersection identifies the two possible preimages.
private lemma globalBij (b : ∀ s ∈ K.faces, BijOn F (hull s) (hull s)) :
    BijOn F K.space K.space := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, u⟩ := mem_space_iff.mp hx
    exact convexHull_subset_space hs ((b s hs).mapsTo u)
  · intro x hx y hy e
    obtain ⟨s, hs, u⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, v⟩ := mem_space_iff.mp hy
    have h : F x ∈ hull s ∩ hull t :=
      ⟨(b s hs).mapsTo u, e.symm ▸ (b t ht).mapsTo v⟩
    have k := meetFace hs ht ⟨_, h⟩
    rw [meetHull hs ht] at h
    obtain ⟨z, hz, ez⟩ := (b _ k).surjOn h
    rw [← meetHull hs ht] at hz
    exact ((b s hs).injOn hz.1 u ez).symm.trans ((b t ht).injOn hz.2 v (ez.trans e))
  · intro y hy
    obtain ⟨s, hs, v⟩ := mem_space_iff.mp hy
    obtain ⟨x, u, e⟩ := (b s hs).surjOn v
    exact ⟨x, convexHull_subset_space hs u, e⟩

private lemma makeHomeo (fin : K.faces.Finite) (c : Continuous F)
    (b : ∀ s ∈ K.faces, BijOn F (hull s) (hull s)) :
    ∃ p : K.space ≃ₜ K.space, ∀ x : K.space, (p x).val = F x.val := by
  have hc : IsCompact K.space := fin.isCompact_biUnion (f := hull) (fun s _ => compactHull s)
  have : CompactSpace K.space := isCompact_iff_compactSpace.mp hc
  have h := globalBij b
  let e := Equiv.ofBijective (h.mapsTo.restrict F K.space K.space) h.bijective
  have ce : Continuous e := by
    change Continuous (fun x : K.space => (⟨F x.val, h.mapsTo x.property⟩ : K.space))
    exact (c.comp continuous_subtype_val).subtype_mk (fun x => h.mapsTo x.property)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) ce, fun _ => rfl⟩

-- Difference quotients along the relative interior stay in the direction space.
private lemma tangent {x v : Space n} (m : MapsTo F (hull s) (hull s))
    (d : DifferentiableAt ℝ F x) (hx : x ∈ intrinsicInterior ℝ (hull s))
    (hv : v ∈ (affineSpan ℝ (s : Set (Space n))).direction) :
    fderiv ℝ F x v ∈ (affineSpan ℝ (s : Set (Space n))).direction := by
  have eq : affineSpan ℝ (hull s) = affineSpan ℝ (s : Set (Space n)) :=
    by simp [hull]
  rw [← eq] at hv ⊢
  obtain ⟨p, hp, rfl⟩ := mem_intrinsicInterior.mp hx
  let L : ℝ → affineSpan ℝ (hull s) := fun r =>
    ⟨(p : Space n) + r • v, by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ (hull s)).direction.smul_mem r hv) p.property⟩
  have cont : Continuous L :=
    (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
  have base : L 0 = p := Subtype.ext (by simp [L])
  have mem : ∀ᶠ r : ℝ in 𝓝 0, (p : Space n) + r • v ∈ hull s :=
    (show Tendsto L (𝓝 0) (𝓝 p) by simpa only [base] using cont.tendsto 0)
      (mem_interior_iff_mem_nhds.mp hp)
  have h0 := interior_subset hp
  let D := (affineSpan ℝ (hull s)).direction
  apply D.closed_of_finiteDimensional.mem_of_tendsto
    (d.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  have punct : ∀ᶠ r : ℝ in 𝓝[≠] 0, (p : Space n) + r • v ∈ hull s :=
    mem.filter_mono nhdsWithin_le_nhds
  filter_upwards [punct] with r hr
  exact D.smul_mem _ (AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ (m hr)) (subset_affineSpan ℝ _ (m h0)))

private def FlatTo (F : Space n → Space n) (A : Set (Space n)) : Prop :=
  ∀ x ∈ A, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x,
    ∃ z ∈ A, dist (F y) z ≤ C * dist y x ^ (m + 1)

private lemma flatAfter {A : Set (Space n)} (hf : FlatTo F A)
    (mg : MapsTo G A A) {L : ℝ} (hl : 0 ≤ L)
    (lg : ∀ x y, dist (G x) (G y) ≤ L * dist x y) : FlatTo (G ∘ F) A := by
  intro x hx m
  obtain ⟨C, hc, b⟩ := hf x hx m
  refine ⟨L * C, mul_nonneg hl hc, ?_⟩
  filter_upwards [b] with y hy
  obtain ⟨z, hz, e⟩ := hy
  refine ⟨G z, mg hz, ?_⟩
  rw [Function.comp_apply, mul_assoc]
  exact (lg _ _).trans (mul_le_mul_of_nonneg_left e hl)

private lemma flatBefore {A : Set (Space n)} (hg : FlatTo G A)
    (mf : MapsTo F A A) (cf : Continuous F) {L : ℝ} (hl : 0 ≤ L)
    (lf : ∀ x y, dist (F x) (F y) ≤ L * dist x y) : FlatTo (G ∘ F) A := by
  intro x hx m
  obtain ⟨C, hc, b⟩ := hg _ (mf hx) m
  refine ⟨C * L ^ (m + 1), mul_nonneg hc (pow_nonneg hl _), ?_⟩
  filter_upwards [(cf.tendsto x).eventually b] with y hy
  obtain ⟨z, hz, e⟩ := hy
  refine ⟨z, hz, e.trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (lf y x) _) hc

private def Acts (K : OMA.S_arxiv_2611_16672_c2.Complex n) (F : Space n → Space n) : Prop :=
  ContDiff ℝ ∞ F ∧ (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, dist (F x) (F y) ≤ L * dist x y) ∧
  DefinableGraph true univ (fun x : K.space => F x.val) ∧
  ∀ s ∈ K.faces, BijOn F (hull s) (hull s) ∧
    ∀ x ∈ intrinsicInterior ℝ (hull s), F x ∈ intrinsicInterior ℝ (hull s) ∧
      ∀ v ∈ (affineSpan ℝ (s : Set (Space n))).direction, fderiv ℝ F x v = 0 → v = 0

private lemma composeActs (fin : K.faces.Finite) (hf : Acts K F) (hg : Acts K G) :
    Acts K (G ∘ F) := by
  obtain ⟨df, ⟨L, hl, lf⟩, gf, af⟩ := hf
  obtain ⟨dg, ⟨M, hm, lg⟩, gg, ag⟩ := hg
  refine ⟨dg.comp df, ⟨M * L, mul_nonneg hm hl, ?_⟩, ?_, ?_⟩
  · intro x y
    rw [mul_assoc]
    exact (lg _ _).trans (mul_le_mul_of_nonneg_left (lf x y) hm)
  · obtain ⟨p, ep⟩ := makeHomeo fin df.continuous (fun s hs => (af s hs).1)
    obtain ⟨q, eq⟩ := makeHomeo fin dg.continuous (fun s hs => (ag s hs).1)
    have dp : DefinableGraph true univ (fun x => (p x).val) := by
      simpa only [ep] using gf
    have dq : DefinableGraph true univ (fun x => (q x).val) := by
      simpa only [eq] using gg
    simpa only [Homeomorph.trans_apply, eq, ep, Function.comp_apply] using
      OMA.R_arxiv_2611_16672_c2_R2.graph_comp p q dp dq
  intro s hs
  refine ⟨(ag s hs).1.comp (af s hs).1, ?_⟩
  intro x hx
  obtain ⟨u, i⟩ := (af s hs).2 x hx
  obtain ⟨v, j⟩ := (ag s hs).2 _ u
  refine ⟨v, ?_⟩
  intro w hw e
  have d := df.differentiable (by simp) x
  rw [fderiv_comp x (dg.differentiable (by simp) _) d, ContinuousLinearMap.comp_apply] at e
  exact i _ hw (j _ (tangent (af s hs).1.mapsTo d hx hw) e)

private lemma flatten (fin : K.faces.Finite)
    (step : ∀ s ∈ K.faces, ∃ F, Acts K F ∧ FlatTo F (hull s))
    (S : Finset (Finset (Space n))) (sub : ∀ s ∈ S, s ∈ K.faces) :
    ∃ F, Acts K F ∧ ∀ s ∈ S, FlatTo F (hull s) := by
  induction S using Finset.induction_on with
  | empty =>
    rcases K.faces.eq_empty_or_nonempty with e | ⟨s, hs⟩
    · have emp (x : K.space) : False := by
        obtain ⟨t, ht, _⟩ := mem_space_iff.mp x.property
        rw [e] at ht
        exact ht
      refine ⟨id, ⟨contDiff_id, ⟨1, zero_le_one, by simp⟩, ?_, ?_⟩, by simp⟩
      · unfold DefinableGraph
        suffices ∀ A : Set ((Fin n ⊕ Fin n) → ℝ), (∀ z ∈ A, False) →
            (univ : Set ℝ).Definable (analyticLanguage true) A by
          apply this
          rintro z ⟨x, _⟩
          exact emp x
        intro A ha
        rw [Set.eq_empty_of_forall_notMem ha]
        exact Set.definable_empty
      · simp [e]
    · obtain ⟨F, hf, _⟩ := step s hs
      exact ⟨F, hf, by simp⟩
  | @insert s S _ ih =>
    obtain ⟨F, hf, old⟩ := ih (fun t ht => sub t (Finset.mem_insert_of_mem ht))
    have hs := sub s (Finset.mem_insert_self _ _)
    obtain ⟨G, hg, new⟩ := step s hs
    refine ⟨G ∘ F, composeActs fin hf hg, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h
    · obtain ⟨L, hl, lf⟩ := hf.2.1
      exact flatBefore new (hf.2.2.2 _ hs).1.mapsTo hf.1.continuous hl lf
    · obtain ⟨M, hm, lg⟩ := hg.2.1
      exact flatAfter (old t h) (hg.2.2.2 t (sub t (Finset.mem_insert_of_mem h))).1.mapsTo hm lg

private lemma affineSmooth (a : Space n →ᵃ[ℝ] ℝ) : ContDiff ℝ ∞ a := by
  rw [a.decomp]
  change ContDiff ℝ ∞ (fun x => (LinearMap.toContinuousLinearMap a.linear) x + a 0)
  exact (LinearMap.toContinuousLinearMap a.linear).contDiff.add contDiff_const

private lemma affineBound (a : Space n →ᵃ[ℝ] ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, dist (a x) (a y) ≤ L * dist x y := by
  let l := (LinearMap.toContinuousLinearMap a.linear)
  refine ⟨‖l‖, norm_nonneg _, ?_⟩
  intro x y
  rw [dist_eq_norm_vsub ℝ, ← a.linearMap_vsub, dist_eq_norm_vsub (Space n)]
  exact l.le_opNorm (x -ᵥ y)

private lemma affineSum (a : Space n →ᵃ[ℝ] ℝ) {w : Space n → ℝ}
    (h : ∑ i ∈ s, w i = 1) :
    a (∑ i ∈ s, w i • i) = ∑ i ∈ s, w i * a i := by
  have e := s.map_affineCombination id w h a
  rw [s.affineCombination_eq_linear_combination id w h,
    s.affineCombination_eq_linear_combination (a ∘ id) w h] at e
  simpa only [id_eq, Function.comp_apply, smul_eq_mul] using e

private def Separates (s t : Finset (Space n)) (a : Space n) : Prop :=
  ∃ l : Space n →ᵃ[ℝ] ℝ, (∀ i ∈ s, if i ∈ t then l i = 0 else dist i a ≤ l i) ∧
    ∀ j ∈ t, l j ≤ 0

private def RegularPair (A B : Set (Space n)) : Prop :=
  (A ∩ B).Nonempty → ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ A, ∀ y ∈ B,
    ∃ z ∈ A ∩ B, dist x z ≤ L * dist x y

-- Transfer the discarded weights to a, paying at most the value of l.
private lemma regular (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (sep : ∀ a ∈ s ∩ t, Separates s t a) : RegularPair (hull s) (hull t) := by
  intro h
  obtain ⟨a, ha⟩ := nonempty_of_mem_faces (meetFace hs ht h)
  obtain ⟨l, ls, lt⟩ := sep a ha
  obtain ⟨L, hl, lip⟩ := affineBound l
  refine ⟨L, hl, ?_⟩
  intro x hx y hy
  obtain ⟨w, hw, sw, rfl⟩ := inHull hx
  obtain ⟨u, hu, su, rfl⟩ := inHull hy
  let p (i : Space n) := if i ∈ t then i else a
  refine ⟨∑ i ∈ s, w i • p i, ?_, ?_⟩
  · rw [meetHull hs ht]
    unfold hull
    apply (convex_convexHull ℝ _).sum_mem hw sw
    intro i hi
    apply subset_convexHull
    by_cases v : i ∈ t
    · rw [show p i = i from if_pos v]
      exact Finset.mem_inter.mpr ⟨hi, v⟩
    · rw [show p i = a from if_neg v]
      exact ha
  · have neg : l (∑ j ∈ t, u j • j) ≤ 0 := by
      rw [affineSum l su]
      exact Finset.sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (hu j hj) (lt j hj)
    calc
      _ ≤ ∑ i ∈ s, w i * l i := by
        refine dist_sum_sum_le_of_le _ ?_
        intro i hi
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
        apply mul_le_mul_of_nonneg_left _ (hw i hi)
        have e := ls i hi
        by_cases v : i ∈ t
        · rw [if_pos v] at e
          simp [p, v, e]
        · rw [if_neg v] at e
          simpa [p, v] using e
      _ = l (∑ i ∈ s, w i • i) := (affineSum l sw).symm
      _ ≤ l (∑ i ∈ s, w i • i) - l (∑ j ∈ t, u j • j) := (le_sub_self_iff _).mpr neg
      _ ≤ dist (l (∑ i ∈ s, w i • i)) (l (∑ j ∈ t, u j • j)) := by
        rw [Real.dist_eq]
        exact le_abs_self _
      _ ≤ _ := lip _ _

private def Flat (f : Space n → ℝ) (A : Set (Space n)) : Prop :=
  ∀ x ∈ A, ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, |f y| ≤ C * dist y x ^ (m + 1)

private def Cut (A B : Set (Space n)) : Prop :=
  ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → Flat f (A ∩ B) →
    ∃ g : Space n → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, |g y| ≤ |f y|) ∧
      (∀ x ∈ A \ B, g =ᶠ[𝓝 x] f) ∧ ∀ x ∈ B \ A, g =ᶠ[𝓝 x] (fun _ => 0)

variable {A B : Set (Space n)} {f g : Space n → ℝ}

private lemma flatZero (A : Set (Space n)) : Flat (fun _ => 0) A := by
  intro x _ m
  exact ⟨0, Eventually.of_forall fun _ => by simp⟩

private lemma flatValue (h : Flat f A) {x} (hx : x ∈ A) : f x = 0 := by
  obtain ⟨C, b⟩ := h x hx 0
  have e : |f x| ≤ 0 := by simpa using b.self_of_nhds
  exact abs_eq_zero.mp (le_antisymm e (abs_nonneg _))

private lemma flatSub (hf : Flat f A) (hg : Flat g A) : Flat (fun y => f y - g y) A := by
  intro x hx m
  obtain ⟨C, b⟩ := hf x hx m
  obtain ⟨D, c⟩ := hg x hx m
  refine ⟨C + D, ?_⟩
  filter_upwards [b, c] with y u v
  rw [add_mul, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add u (by rwa [abs_neg]))

private lemma dominated (hf : Flat f A) (b : ∀ y, |g y| ≤ |f y|) : Flat g A := by
  intro x hx m
  obtain ⟨C, h⟩ := hf x hx m
  exact ⟨C, h.mono fun y hy => (b y).trans hy⟩

private lemma cutOnce (cut : Cut A B) (df : ContDiff ℝ ∞ f) (h : Flat f (A ∩ B)) :
    ∃ g : Space n → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, |g y| ≤ |f y|) ∧
      Flat (fun y => f y - g y) A ∧ Flat g B := by
  obtain ⟨g, dg, b, u, v⟩ := cut f df h
  have hg := dominated h b
  refine ⟨g, dg, b, ?_, ?_⟩
  · intro x hx m
    by_cases k : x ∈ B
    · exact flatSub h hg x ⟨hx, k⟩ m
    refine ⟨0, ?_⟩
    filter_upwards [u x ⟨hx, k⟩] with y hy
    simp [hy]
  · intro x hx m
    by_cases k : x ∈ A
    · exact hg x ⟨k, hx⟩ m
    refine ⟨0, ?_⟩
    filter_upwards [v x ⟨hx, k⟩] with y hy
    simp [hy]

private lemma cutMany (S : Finset (Finset (Space n))) (df : ContDiff ℝ ∞ f)
    (cut : ∀ t ∈ S, Cut A (hull t)) (h : ∀ t ∈ S, Flat f (A ∩ hull t)) :
    ∃ g : Space n → ℝ, ContDiff ℝ ∞ g ∧ Flat (fun y => f y - g y) A ∧
      ∀ t ∈ S, Flat g (hull t) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f, df, by simpa only [sub_self] using flatZero A, by simp⟩
  | @insert t S _ ih =>
    obtain ⟨g, dg, e, old⟩ := ih (fun r hr => cut r (Finset.mem_insert_of_mem hr))
      (fun r hr => h r (Finset.mem_insert_of_mem hr))
    have sub : Flat (fun y => f y - g y) (A ∩ hull t) := fun x hx => e x hx.1
    have j : Flat g (A ∩ hull t) := by
      simpa only [sub_sub_cancel] using flatSub (h t (Finset.mem_insert_self _ _)) sub
    obtain ⟨q, dq, b, k, a⟩ := cutOnce (cut t (Finset.mem_insert_self _ _)) dg j
    refine ⟨q, dq, ?_, ?_⟩
    · have r : Flat (fun y => g y - f y) A := by
        apply dominated e
        intro y
        exact le_of_eq (abs_sub_comm _ _)
      simpa only [sub_sub_sub_cancel_left] using flatSub k r
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | u
      · exact a
      · exact dominated (old _ u) b

private lemma assemble (S : Finset (Finset (Space n))) (a : Finset (Space n) → Space n → ℝ)
    (da : ∀ s ∈ S, ContDiff ℝ ∞ (a s))
    (cut : ∀ s ∈ S, ∀ t ∈ S, Cut (hull s) (hull t))
    (compat : ∀ s ∈ S, ∀ t ∈ S, Flat (fun y => a s y - a t y) (hull s ∩ hull t)) :
    ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧ ∀ s ∈ S, Flat (fun y => a s y - f y) (hull s) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, contDiff_const, by simp⟩
  | @insert s S _ ih =>
    have inc : ∀ t ∈ S, t ∈ insert s S := fun _ h => Finset.mem_insert_of_mem h
    have hs := Finset.mem_insert_self s S
    obtain ⟨f, df, old⟩ := ih (fun t h => da t (inc _ h))
      (fun t h r k => cut t (inc _ h) r (inc _ k))
      (fun t h r k => compat t (inc _ h) r (inc _ k))
    have agree (t) (ht : t ∈ S) : Flat (fun y => a s y - f y) (hull s ∩ hull t) := by
      have u : Flat (fun y => a t y - f y) (hull s ∩ hull t) := fun x hx => old t ht x hx.2
      have v : Flat (fun y => a t y - a s y) (hull s ∩ hull t) := by
        rw [inter_comm]
        exact compat t (inc t ht) s hs
      simpa only [sub_sub_sub_cancel_left] using flatSub u v
    obtain ⟨g, dg, e, z⟩ := cutMany S ((da s hs).sub df)
      (fun t h => cut s hs t (inc _ h)) agree
    refine ⟨fun y => f y + g y, df.add dg, ?_⟩
    intro t ht
    rw [show (fun y => a t y - (f y + g y)) = (fun y => a t y - f y - g y)
      from funext fun y => (sub_sub _ _ _).symm]
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact e
    · exact flatSub (old t h) (z t h)

-- An affine extension of one Kronecker delta on the vertices of s.
private lemma coord (hs : s ∈ K.faces) (i : Space n) :
    ∃ a : Space n →ᵃ[ℝ] ℝ, ∀ j ∈ s, a j = if i = j then 1 else 0 := by
  by_cases hi : i ∈ s
  · obtain ⟨T, sub, ind, span⟩ :=
      exists_subset_affineIndependent_affineSpan_eq_top (s := (s : Set (Space n))) (K.indep hs)
    let b : AffineBasis T ℝ (Space n) :=
      ⟨Subtype.val, ind, by rw [Subtype.range_coe]; exact span⟩
    refine ⟨b.coord ⟨i, sub hi⟩, ?_⟩
    intro j hj
    by_cases e : i = j
    · subst j
      rw [if_pos rfl]
      exact b.coord_apply_eq ⟨i, sub hi⟩
    · rw [if_neg e]
      exact b.coord_apply_ne (i := ⟨i, sub hi⟩) (j := ⟨j, sub hj⟩)
        (fun h => e (congrArg Subtype.val h))
  · refine ⟨0, ?_⟩
    intro j hj
    rw [if_neg (show i ≠ j from fun e => hi (e.symm ▸ hj))] <;> rfl

private lemma pullFlat {a b : Space n →ᵃ[ℝ] ℝ} (e : ∀ j ∈ s, a j = b j)
    (h : FlatTo F (hull s)) : Flat (fun y => a (F y) - b (F y)) (hull s) := by
  obtain ⟨L, hl, lip⟩ := affineBound (a - b)
  intro x hx m
  obtain ⟨C, _, k⟩ := h x hx m
  refine ⟨L * C, ?_⟩
  filter_upwards [k] with y hy
  obtain ⟨z, hz, u⟩ := hy
  have ez : (a - b) z = 0 := by
    obtain ⟨w, _, sw, rfl⟩ := inHull hz
    change a (∑ i ∈ s, w i • i) - b (∑ i ∈ s, w i • i) = 0
    rw [affineSum a sw, affineSum b sw, sub_eq_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [e j hj]
  have v := (lip (F y) z).trans (mul_le_mul_of_nonneg_left u hl)
  rw [ez, Real.dist_eq, sub_zero, ← mul_assoc] at v
  exact v

private lemma oneWeight (fin : K.faces.Finite) (df : ContDiff ℝ ∞ F)
    (flat : ∀ s ∈ K.faces, FlatTo F (hull s))
    (cut : ∀ s ∈ K.faces, ∀ t ∈ K.faces, Cut (hull s) (hull t)) (i : Space n) :
    ∃ w : Space n → ℝ, ContDiff ℝ ∞ w ∧
      ∀ s ∈ K.faces, ∀ x ∈ hull s, ∀ u : Space n → ℝ, ∑ j ∈ s, u j = 1 →
        ∑ j ∈ s, u j • j = F x → w x = if i ∈ s then u i else 0 := by
  have ex (s : Finset (Space n)) :
      ∃ a : Space n →ᵃ[ℝ] ℝ, s ∈ K.faces → ∀ j ∈ s, a j = if i = j then 1 else 0 := by
    by_cases hs : s ∈ K.faces
    · obtain ⟨a, h⟩ := coord hs i
      exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose a ha using ex
  have compat (s) (hs : s ∈ K.faces) (t) (ht : t ∈ K.faces) :
      Flat (fun y => a s (F y) - a t (F y)) (hull s ∩ hull t) := by
    intro x hx
    have h := meetFace hs ht ⟨x, hx⟩
    rw [meetHull hs ht] at hx
    refine pullFlat (a := a s) (b := a t) ?_ (flat _ h) x hx
    intro j hj
    rw [ha s hs j (Finset.mem_inter.mp hj).1, ha t ht j (Finset.mem_inter.mp hj).2]
  have mem (s) (hs : s ∈ fin.toFinset) := fin.mem_toFinset.mp hs
  obtain ⟨w, dw, ew⟩ := assemble fin.toFinset (fun s x => a s (F x))
    (fun s _ => (affineSmooth (a s)).comp df)
    (fun s hs t ht => cut s (mem _ hs) t (mem _ ht))
    (fun s hs t ht => compat s (mem _ hs) t (mem _ ht))
  refine ⟨w, dw, ?_⟩
  intro s hs x hx u su eu
  have e : a s (F x) - w x = 0 := flatValue (ew s (fin.mem_toFinset.mpr hs)) hx
  rw [← sub_eq_zero.mp e, ← eu, affineSum (a s) su]
  calc
    _ = ∑ j ∈ s, if i = j then u j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ha s hs j hj]
      split <;> simp
    _ = _ := by simp

private lemma weights (fin : K.faces.Finite) (df : ContDiff ℝ ∞ F)
    (maps : ∀ s ∈ K.faces, MapsTo F (hull s) (hull s))
    (flat : ∀ s ∈ K.faces, FlatTo F (hull s))
    (cut : ∀ s ∈ K.faces, ∀ t ∈ K.faces, Cut (hull s) (hull t)) :
    ∃ (V : Finset (Space n)) (w : Space n → Space n → ℝ),
      (∀ i ∈ V, ContDiff ℝ ∞ (w i)) ∧
      ∀ s ∈ K.faces, ∀ x ∈ hull s, (∀ i ∈ V, 0 ≤ w i x) ∧
        (∑ i ∈ V, w i x = 1) ∧ (∀ i ∈ V, w i x ≠ 0 → i ∈ s) ∧
        ∑ i ∈ V, w i x • i = F x := by
  choose w dw ew using oneWeight fin df flat cut
  let V := fin.toFinset.biUnion id
  refine ⟨V, w, fun i _ => dw i, ?_⟩
  intro s hs x hx
  have sub : s ⊆ V := fun i hi => Finset.mem_biUnion.mpr ⟨s, fin.mem_toFinset.mpr hs, hi⟩
  obtain ⟨u, hu, su, eu⟩ := inHull (maps s hs hx)
  have onS (i) (hi : i ∈ s) : w i x = u i := (ew i s hs x hx u su eu).trans (if_pos hi)
  have offS (i) (hi : i ∉ s) : w i x = 0 := (ew i s hs x hx u su eu).trans (if_neg hi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _
    by_cases hi : i ∈ s
    · rw [onS i hi]
      exact hu i hi
    · exact le_of_eq (offS i hi).symm
  · calc
      _ = ∑ i ∈ s, w i x := by
        symm
        apply Finset.sum_subset sub
        exact fun i _ hi => offS i hi
      _ = ∑ i ∈ s, u i := Finset.sum_congr rfl onS
      _ = 1 := su
  · intro i _ h
    by_contra hi
    exact h (offS i hi)
  · calc
      _ = ∑ i ∈ s, w i x • i := by
        symm
        apply Finset.sum_subset sub
        intro i _ hi
        rw [offS i hi, zero_smul]
      _ = ∑ i ∈ s, u i • i := Finset.sum_congr rfl fun i hi => by rw [onS i hi]
      _ = F x := eu

end

def H1 : Prop :=
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n), K.faces.Finite →
    ∀ t ∈ K.faces, ∃ F : Space n → Space n,
      ContDiff ℝ ∞ F ∧ (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, dist (F x) (F y) ≤ L * dist x y) ∧
      DefinableGraph true univ (fun x : K.space => F x.val) ∧
      (∀ s ∈ K.faces, BijOn F (hull s) (hull s) ∧
        ∀ x ∈ intrinsicInterior ℝ (hull s), F x ∈ intrinsicInterior ℝ (hull s) ∧
          ∀ v ∈ (affineSpan ℝ (s : Set (Space n))).direction, fderiv ℝ F x v = 0 → v = 0) ∧
      ∀ x ∈ hull t, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x,
        ∃ z ∈ hull t, dist (F y) z ≤ C * dist y x ^ (m + 1)

def H2 : Prop :=
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n),
    ∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ a ∈ s ∩ t,
      ∃ l : Space n →ᵃ[ℝ] ℝ, (∀ i ∈ s, if i ∈ t then l i = 0 else dist i a ≤ l i) ∧
        ∀ j ∈ t, l j ≤ 0

def H3 : Prop :=
  ∀ (n : ℕ) (A B : Set (Space n)), IsCompact A → IsCompact B →
    ((A ∩ B).Nonempty → ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ A, ∀ y ∈ B,
      ∃ z ∈ A ∩ B, dist x z ≤ L * dist x y) →
    ∀ f : Space n → ℝ, ContDiff ℝ ∞ f →
      (∀ x ∈ A ∩ B, ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, |f y| ≤ C * dist y x ^ (m + 1)) →
      ∃ g : Space n → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, |g y| ≤ |f y|) ∧
        (∀ x ∈ A \ B, g =ᶠ[𝓝 x] f) ∧ ∀ x ∈ B \ A, g =ᶠ[𝓝 x] (fun _ => 0)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2611_16672_c2_R2.H2 := by
  intro pinch sep splitCut n K fin
  have step (t) (ht : t ∈ K.faces) : ∃ F, Acts K F ∧ FlatTo F (hull t) := by
    obtain ⟨F, df, lip, graph, act, flat⟩ := pinch n K fin t ht
    exact ⟨F, ⟨df, lip, graph, act⟩, flat⟩
  obtain ⟨F, ⟨df, _, graph, act⟩, hf⟩ :=
    flatten fin step fin.toFinset (fun _ h => fin.mem_toFinset.mp h)
  obtain ⟨p, ep⟩ := makeHomeo fin df.continuous (fun s hs => (act s hs).1)
  have cut (s) (hs : s ∈ K.faces) (t) (ht : t ∈ K.faces) : Cut (hull s) (hull t) :=
    splitCut n _ _ (compactHull s) (compactHull t) (regular hs ht (sep n K s hs t ht))
  obtain ⟨V, w, dw, face⟩ := weights fin df (fun s hs => (act s hs).1.mapsTo)
    (fun s hs => hf s (fin.mem_toFinset.mpr hs)) cut
  let P (x : Space n) := ∑ i ∈ V, w i x • i
  have dp : ContDiff ℝ ∞ P := ContDiff.sum fun i hi => (dw i hi).smul_const i
  have agree (s) (hs : s ∈ K.faces) : EqOn P F (hull s) := by
    intro x hx
    exact (face s hs x hx).2.2.2
  refine ⟨p, ?_, V, w, dw, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ep] using graph
  · intro x hx
    obtain ⟨s, hs, u⟩ := mem_space_iff.mp hx
    exact (face s hs x u).1
  · intro x hx
    obtain ⟨s, hs, u⟩ := mem_space_iff.mp hx
    exact (face s hs x u).2.1
  · exact fun s hs x hx => (face s hs x hx).2.2.1
  · intro x
    obtain ⟨s, hs, u⟩ := mem_space_iff.mp x.property
    exact (agree s hs u).trans (ep x).symm
  intro s hs
  have map : MapsTo F (hull s) (hull s) := (act s hs).1.mapsTo
  change MapsTo P (hull s) (hull s) ∧ _
  constructor
  · intro x hx
    rw [agree s hs hx]
    exact map hx
  intro x hx
  obtain ⟨inside, inj⟩ := (act s hs).2 x hx
  constructor
  · change P x ∈ intrinsicInterior ℝ (hull s)
    rw [agree s hs (intrinsicInterior_subset hx)]
    exact inside
  intro v hv
  have d := df.differentiable (by simp) x
  have eq := OMA.R_arxiv_2611_16672_c2_R2.on_simplex (s := (s : Set (Space n))) hx hv (agree s hs)
    (dp.differentiable (by simp) x) d
  change fderiv ℝ P x v ∈ (affineSpan ℝ (s : Set (Space n))).direction ∧
    (fderiv ℝ P x v = 0 → v = 0)
  rw [eq]
  exact ⟨tangent map d hx hv, inj v hv⟩

end OMA.R_arxiv_2611_16672_c2_R2_H2_R1
