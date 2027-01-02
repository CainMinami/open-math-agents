import OMAStatements.S_arxiv_2104_02766_c2
import Mathlib

/-!
Proof of arxiv-2104.02766-c2. Source of the result: V. Koppen, J. Faria Martins, P. Purdon Martin,
https://arxiv.org/abs/2104.02766, section on the (G,1,X,1)-case of the model.

Argument. The ground states are the functions on the gauge classes of fully flat colourings. A fully
flat colouring of a triangulation is the same as a pair (labels of the vertices by X, labels of the
oriented edges by G) which is flat on triangles and compatible on edges, as in the lemma of the
paper; here one uses that the link of a vertex of a triangulated surface is connected and that every
simplex lies in a triangle. Such a pair is a 1-cocycle on the cover by open stars of vertices. In
place of the classification theorem of Brown and Higgins used in the paper, the cocycles on the
covers coming from two triangulations are compared directly: the covering space with fibre G defined
by a cocycle is trivial over each open star of the other triangulation, as open stars are simply
connected, and overlaps of open stars are connected, so the comparison of trivialisations is a
cocycle on the other cover; this is a bijection on gauge classes.
-/

open Topology Set

namespace HK

/-- A cover by open simply connected sets with preconnected double overlaps. -/
structure Cover (S : Type) [TopologicalSpace S] where
  V : Type
  U : V → Set S
  isOpen : ∀ v, IsOpen (U v)
  cover : ∀ p, ∃ v, p ∈ U v
  sc : ∀ v, SimplyConnectedSpace (U v)
  lpc : ∀ v, LocallyPathConnectedSpace (U v)
  conn : ∀ v w, IsPreconnected (U v ∩ U w)

variable {S : Type} [TopologicalSpace S]

/-- cocycle data on a cover -/
structure Coc (C : Cover S) (G X : Type) [Group G] [MulAction G X] where
  g : C.V → C.V → G
  x : C.V → X
  coc : ∀ u v w, (C.U u ∩ C.U v ∩ C.U w).Nonempty → g u v * g v w = g u w
  act : ∀ u v, (C.U u ∩ C.U v).Nonempty → x u = g u v • x v

section
variable {G X : Type} [Group G] [MulAction G X]

theorem Coc.self {C : Cover S} (c : Coc C G X) {u : C.V} (h : (C.U u).Nonempty) : c.g u u = 1 := by
  have := c.coc u u u (by simpa using h)
  simpa using this

theorem Coc.symm {C : Cover S} (c : Coc C G X) {u v : C.V} (h : (C.U u ∩ C.U v).Nonempty) :
    c.g v u = (c.g u v)⁻¹ := by
  have h1 := c.coc u v u (by obtain ⟨p, hp⟩ := h; exact ⟨p, hp, hp.1⟩)
  rw [c.self (h.mono inter_subset_left)] at h1
  exact eq_inv_of_mul_eq_one_right h1

def Coc.Equiv {C : Cover S} (c d : Coc C G X) : Prop :=
  ∃ a : C.V → G, (∀ u v, (C.U u ∩ C.U v).Nonempty → d.g u v = a u * c.g u v * (a v)⁻¹) ∧
    ∀ u, (C.U u).Nonempty → d.x u = a u • c.x u

/-- two cocycles on two covers match -/
def Match {C D : Cover S} (c : Coc C G X) (d : Coc D G X) : Prop :=
  ∃ φ : C.V → D.V → S → G,
    (∀ v w, @ContinuousOn S G _ ⊥ (φ v w) (C.U v ∩ D.U w)) ∧
    (∀ u v w, ∀ p ∈ C.U u ∩ C.U v ∩ D.U w, φ u w p = c.g u v * φ v w p) ∧
    (∀ v w w', ∀ p ∈ C.U v ∩ (D.U w ∩ D.U w'), φ v w' p = φ v w p * d.g w w') ∧
    (∀ v w, ∀ p ∈ C.U v ∩ D.U w, c.x v = φ v w p • d.x w)

theorem Match.symm {C D : Cover S} {c : Coc C G X} {d : Coc D G X} (h : Match c d) :
    Match d c := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  refine ⟨fun w v p => (φ v w p)⁻¹, ?_, ?_, ?_, ?_⟩
  · intro w v
    let _ : TopologicalSpace G := ⊥
    have _ : DiscreteTopology G := ⟨rfl⟩
    rw [inter_comm]
    exact (continuous_of_discreteTopology (f := fun a : G => a⁻¹)).comp_continuousOn (h1 v w)
  · rintro w w' v p ⟨⟨hp1, hp2⟩, hp3⟩
    have := h3 v w w' p ⟨hp3, hp1, hp2⟩
    simp only [this]; group
  · rintro w v v' p ⟨hp1, hp2, hp3⟩
    have := h2 v v' w p ⟨⟨hp2, hp3⟩, hp1⟩
    simp only [this]; group
  · rintro w v p ⟨hp1, hp2⟩
    simp only [h4 v w p ⟨hp2, hp1⟩, inv_smul_smul]

/-- descent of locally constant functions along an open cover of a preconnected set -/
theorem descent {V Y : Type} [Nonempty Y] (U : V → Set S) (hU : ∀ v, IsOpen (U v))
    (A : Set S) (hA : IsPreconnected A) (hc : ∀ p ∈ A, ∃ v, p ∈ U v) (f : V → S → Y)
    (hf : ∀ v, @ContinuousOn S Y _ ⊥ (f v) (U v ∩ A))
    (hag : ∀ u v, ∀ p ∈ U u ∩ U v ∩ A, f u p = f v p) :
    ∃ y, ∀ v, ∀ p ∈ U v ∩ A, f v p = y := by
  classical
  let _ : TopologicalSpace Y := ⊥
  have _ : DiscreteTopology Y := ⟨rfl⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨Classical.arbitrary Y, fun v p hp => hp.2.elim⟩
  let F : S → Y := fun p => if h : ∃ v, p ∈ U v then f h.choose p else Classical.arbitrary Y
  have hF : ∀ v, ∀ p ∈ U v ∩ A, F p = f v p := by
    intro v p hp
    have h : ∃ v, p ∈ U v := ⟨v, hp.1⟩
    simp only [F, dif_pos h]
    exact hag _ _ p ⟨⟨h.choose_spec, hp.1⟩, hp.2⟩
  have hcont : ContinuousOn F A := by
    apply continuousOn_of_locally_continuousOn
    intro p hp
    obtain ⟨v, hv⟩ := hc p hp
    refine ⟨U v, hU v, hv, ?_⟩
    rw [inter_comm]
    exact (hf v).congr (hF v)
  refine ⟨F q, fun v p hp => ?_⟩
  rw [← hF v p hp]
  exact hA.constant hcont hp.2 hq

/-- trivialisation of a cocycle over a simply connected open set -/
theorem exists_triv (C : Cover S) (c : Coc C G X) (W : Set S) [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] :
    ∃ φ : C.V → S → G, (∀ v, @ContinuousOn S G _ ⊥ (φ v) (C.U v ∩ W)) ∧
      ∀ u v, ∀ p ∈ C.U u ∩ C.U v ∩ W, φ u p = c.g u v * φ v p := by
  classical
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let Z : FiberBundleCore C.V S G :=
    { baseSet := C.U
      isOpen_baseSet := C.isOpen
      indexAt := fun p => (C.cover p).choose
      mem_baseSet_at := fun p => (C.cover p).choose_spec
      coordChange := fun i j _ a => c.g j i * a
      coordChange_self := fun i p hp a => by rw [c.self ⟨p, hp⟩, one_mul]
      continuousOn_coordChange := fun i j =>
        ((continuous_of_discreteTopology (f := fun a : G => c.g j i * a)).comp
          continuous_snd).continuousOn
      coordChange_comp := fun i j k p hp a => by
        rw [← mul_assoc, c.coc k j i ⟨p, ⟨hp.2, hp.1.2⟩, hp.1.1⟩] }
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  obtain ⟨w0⟩ : Nonempty W := inferInstance
  let e0 : Z.TotalSpace := ⟨w0.1, (1 : G)⟩
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C(W, S)) w0 e0 rfl
  have hs' : ∀ w : W, Z.proj (s w) = w.1 := fun w => congrFun hs w
  refine ⟨fun v p => if h : p ∈ W then (Z.localTriv v (s ⟨p, h⟩)).2 else 1, ?_, ?_⟩
  · intro v
    rw [continuousOn_iff_continuous_domRestrict]
    have this : ((C.U v ∩ W).domRestrict fun p => if h : p ∈ W then (Z.localTriv v (s ⟨p, h⟩)).2 else 1)
        = fun p : ↥(C.U v ∩ W) => (Z.localTriv v (s ⟨p.1, p.2.2⟩)).2 := by
      funext p
      simp only [Set.domRestrict_apply, dif_pos p.2.2]
    change Continuous ((C.U v ∩ W).domRestrict fun p => if h : p ∈ W then (Z.localTriv v (s ⟨p, h⟩)).2 else 1)
    rw [this]
    refine continuous_snd.comp ?_
    have h1 : Continuous fun p : ↥(C.U v ∩ W) => s ⟨p.1, p.2.2⟩ :=
      s.continuous.comp (by fun_prop)
    refine (Z.localTriv v).continuousOn.comp_continuous h1 ?_
    intro p
    rw [Bundle.Trivialization.mem_source]
    change Z.proj (s ⟨p.1, p.2.2⟩) ∈ C.U v
    rw [hs']; exact p.2.1
  · rintro u v p ⟨⟨hu, hv⟩, hW⟩
    simp only [dif_pos hW]
    have hp := hs' ⟨p, hW⟩
    generalize s ⟨p, hW⟩ = e at hp
    obtain ⟨q, a⟩ := e
    change q = p at hp
    subst hp
    have key : ∀ a : G, c.g u (Z.indexAt q) * a = c.g u v * (c.g v (Z.indexAt q) * a) := by
      intro a
      rw [← mul_assoc, c.coc u v (Z.indexAt q) ⟨q, ⟨hu, hv⟩, Z.mem_baseSet_at q⟩]
    exact key a

theorem exists_match (C D : Cover S) (c : Coc C G X) : ∃ d : Coc D G X, Match c d := by
  have h := fun w => by
    have _ := D.sc w; have _ := D.lpc w
    exact exists_triv C c (D.U w)
  choose φ hφ1 hφ2 using h
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have hne : ∀ w, (D.U w).Nonempty := fun w => by
    have _ := D.sc w
    obtain ⟨p⟩ : Nonempty (D.U w) := inferInstance
    exact ⟨p.1, p.2⟩
  have hg : ∀ w w', ∃ h : G, ∀ v, ∀ p ∈ C.U v ∩ (D.U w ∩ D.U w'), (φ w v p)⁻¹ * φ w' v p = h := by
    intro w w'
    refine descent C.U C.isOpen _ (D.conn w w') (fun p _ => C.cover p)
      (fun v p => (φ w v p)⁻¹ * φ w' v p) ?_ ?_
    · intro v
      exact (continuous_of_discreteTopology (f := fun a : G × G => a.1⁻¹ * a.2)).comp_continuousOn
        (((hφ1 w v).mono (by intro p hp; exact ⟨hp.1, hp.2.1⟩)).prodMk
          ((hφ1 w' v).mono (by intro p hp; exact ⟨hp.1, hp.2.2⟩)))
    · rintro u v p ⟨hp, hw, hw'⟩
      simp only [hφ2 w u v p ⟨hp, hw⟩, hφ2 w' u v p ⟨hp, hw'⟩]
      group
  choose h hh using hg
  have hx : ∀ w, ∃ y : X, ∀ v, ∀ p ∈ C.U v ∩ D.U w, (φ w v p)⁻¹ • c.x v = y := by
    intro w
    have _ : Nonempty X := ⟨c.x (C.cover (hne w).some).choose⟩
    have hcw : IsPreconnected (D.U w) := by simpa using D.conn w w
    refine descent C.U C.isOpen _ hcw (fun p _ => C.cover p)
      (fun v p => (φ w v p)⁻¹ • c.x v) ?_ ?_
    · intro v
      let _ : TopologicalSpace X := ⊥
      exact (continuous_of_discreteTopology (f := fun a : G => a⁻¹ • c.x v)).comp_continuousOn
        (hφ1 w v)
    · rintro u v p ⟨hp, hw⟩
      simp only [hφ2 w u v p ⟨hp, hw⟩, c.act u v ⟨p, hp⟩, ← mul_smul]
      congr 1; group
  choose y hy using hx
  refine ⟨⟨h, y, ?_, ?_⟩, fun v w p => φ w v p, fun v w => hφ1 w v,
    fun u v w p hp => hφ2 w u v p hp, ?_, ?_⟩
  · rintro u v w ⟨p, ⟨hu, hv⟩, hw⟩
    obtain ⟨i, hi⟩ := C.cover p
    rw [← hh u v i p ⟨hi, hu, hv⟩, ← hh v w i p ⟨hi, hv, hw⟩, ← hh u w i p ⟨hi, hu, hw⟩]
    group
  · rintro u v ⟨p, hu, hv⟩
    obtain ⟨i, hi⟩ := C.cover p
    rw [← hh u v i p ⟨hi, hu, hv⟩, ← hy u i p ⟨hi, hu⟩, ← hy v i p ⟨hi, hv⟩, ← mul_smul]
    congr 1; group
  · intro v w w' p hp
    change φ w' v p = φ w v p * h w w'
    rw [← hh w w' v p hp]; group
  · intro v w p hp
    change c.x v = φ w v p • y w
    rw [← hy w v p hp, smul_inv_smul]

theorem match_congr {C D : Cover S} {c c' : Coc C G X} {d d' : Coc D G X} (h : Match c d)
    (h' : Match c' d') (e : c.Equiv c') : d.Equiv d' := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  obtain ⟨φ', h1', h2', h3', h4'⟩ := h'
  obtain ⟨a, ha, hax⟩ := e
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have hb : ∀ w, ∃ b : G, ∀ v, ∀ p ∈ C.U v ∩ D.U w, (φ' v w p)⁻¹ * a v * φ v w p = b := by
    intro w
    have hcw : IsPreconnected (D.U w) := by simpa using D.conn w w
    refine descent C.U C.isOpen _ hcw (fun p _ => C.cover p)
      (fun v p => (φ' v w p)⁻¹ * a v * φ v w p) ?_ ?_
    · intro v
      exact (continuous_of_discreteTopology
        (f := fun q : G × G => q.1⁻¹ * a v * q.2)).comp_continuousOn ((h1' v w).prodMk (h1 v w))
    · rintro u v p ⟨hp, hw⟩
      simp only [h2 u v w p ⟨hp, hw⟩, h2' u v w p ⟨hp, hw⟩, ha u v ⟨p, hp⟩]
      group
  choose b hb using hb
  refine ⟨b, ?_, ?_⟩
  · rintro w w' ⟨p, hw, hw'⟩
    obtain ⟨v, hv⟩ := C.cover p
    have e1 := h3 v w w' p ⟨hv, hw, hw'⟩
    have e2 := h3' v w w' p ⟨hv, hw, hw'⟩
    have e1' : d.g w w' = (φ v w p)⁻¹ * φ v w' p := by rw [e1]; group
    have e2' : d'.g w w' = (φ' v w p)⁻¹ * φ' v w' p := by rw [e2]; group
    rw [← hb w v p ⟨hv, hw⟩, ← hb w' v p ⟨hv, hw'⟩, e1', e2']
    group
  · rintro w ⟨p, hw⟩
    obtain ⟨v, hv⟩ := C.cover p
    have e1 := h4 v w p ⟨hv, hw⟩
    have e2 := h4' v w p ⟨hv, hw⟩
    have e1' : d.x w = (φ v w p)⁻¹ • c.x v := by rw [e1, inv_smul_smul]
    have e2' : d'.x w = (φ' v w p)⁻¹ • c'.x v := by rw [e2, inv_smul_smul]
    rw [← hb w v p ⟨hv, hw⟩, e1', e2', hax v ⟨p, hv⟩, ← mul_smul, ← mul_smul]
    congr 1; group

end

/-- a relation which is total on both sides and respects two equivalence relations in both
directions gives a bijection of the quotients -/
theorem quot_equiv {A B : Type} (r : Setoid A) (s : Setoid B) (R : A → B → Prop)
    (h1 : ∀ a, ∃ b, R a b) (h2 : ∀ b, ∃ a, R a b)
    (h3 : ∀ a a' b b', R a b → R a' b' → (r a a' ↔ s b b')) :
    Nonempty (Quotient r ≃ Quotient s) := by
  choose f hf using h1
  choose g hg using h2
  refine ⟨⟨Quotient.map' f fun a a' h => (h3 _ _ _ _ (hf a) (hf a')).1 h,
    Quotient.map' g fun b b' h => (h3 _ _ _ _ (hg b) (hg b')).2 h, ?_, ?_⟩⟩
  · rintro ⟨a⟩
    exact Quotient.sound ((h3 _ _ _ _ (hg (f a)) (hf a)).2 (s.refl _))
  · rintro ⟨b⟩
    exact Quotient.sound ((h3 _ _ _ _ (hg b) (hf (g b))).1 (r.refl _) |> s.symm)

end HK
namespace HK
open scoped Classical in
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the open star of `v` -/
def star (K : Geometry.SimplicialComplex ℝ E) (v : E) : Set E :=
  {q | q ∈ K.space ∧ ∀ s ∈ K.faces, v ∉ s → q ∉ convexHull ℝ (s : Set E)}

variable {K : Geometry.SimplicialComplex ℝ E}

theorem star_open (hK : K.faces.Finite) (v : E) :
    ∃ O : Set E, IsOpen O ∧ star K v = O ∩ K.space := by
  refine ⟨(⋃ s ∈ {s ∈ K.faces | v ∉ s}, convexHull ℝ (s : Set E))ᶜ, ?_, ?_⟩
  · rw [isOpen_compl_iff]
    refine Set.Finite.isClosed_biUnion (hK.subset (Set.sep_subset _ _)) fun s _ => ?_
    exact (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  · ext q
    simp only [star, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists,
      exists_prop, not_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun s hs => h2 s hs.1 hs.2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun s hs hv => h1 s ⟨hs, hv⟩⟩

theorem mem_of_star {v q : E} (hq : q ∈ star K v) {s : Finset E} (hs : s ∈ K.faces)
    (h : q ∈ convexHull ℝ (s : Set E)) : v ∈ s := by
  by_contra hv
  exact hq.2 s hs hv h

theorem inter_face {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {q : E}
    (h1 : q ∈ convexHull ℝ (s : Set E)) (h2 : q ∈ convexHull ℝ (t : Set E)) :
    s ∩ t ∈ K.faces ∧ q ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
  have h := K.inter_subset_convexHull hs ht ⟨h1, h2⟩
  rw [← Finset.coe_inter] at h
  refine ⟨K.down_closed hs Finset.inter_subset_left ?_, h⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne] at h
  simp at h

theorem star_cover {q : E} (hq : q ∈ K.space) : ∃ v, {v} ∈ K.faces ∧ q ∈ star K v := by
  rw [Geometry.SimplicialComplex.mem_space_iff] at hq
  have hex : ∃ n, ∃ s ∈ K.faces, q ∈ convexHull ℝ (s : Set E) ∧ s.card = n := by
    obtain ⟨s, hs, h⟩ := hq
    exact ⟨_, s, hs, h, rfl⟩
  obtain ⟨s, hs, h, hc⟩ := Nat.find_spec hex
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  refine ⟨v, K.down_closed hs (by simpa using hv) (by simp),
    K.convexHull_subset_space hs h, fun t ht hvt hqt => ?_⟩
  obtain ⟨h1, h2⟩ := inter_face hs ht h hqt
  have h3 : (s ∩ t).card < s.card :=
    Finset.card_lt_card ⟨Finset.inter_subset_left, fun h => hvt (Finset.mem_inter.1 (h hv)).2⟩
  exact Nat.find_min hex (by rw [← hc]; exact h3) ⟨_, h1, h2, rfl⟩

/-- a facet of a simplex is extreme -/
theorem extreme_facet {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {v p a : E}
    (hp : p ∈ convexHull ℝ (s : Set E)) (ha : a ∈ convexHull ℝ (s : Set E))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hq : α • p + β • a ∈ convexHull ℝ ((s.erase v : Finset E) : Set E)) :
    p ∈ convexHull ℝ ((s.erase v : Finset E) : Set E) := by
  by_cases hv : v ∈ s
  swap
  · rwa [Finset.erase_eq_of_notMem hv]
  rw [Finset.mem_convexHull'] at hp ha hq
  obtain ⟨w, hw0, hw1, hwp⟩ := hp
  obtain ⟨u, hu0, hu1, hua⟩ := ha
  obtain ⟨z, hz0, hz1, hzq⟩ := hq
  let z' : E → ℝ := fun x => if x = v then 0 else z x
  have hz' : ∀ f : E → E, ∑ x ∈ s.erase v, z x • x = ∑ x ∈ s, z' x • x := by
    intro _
    rw [← Finset.add_sum_erase s _ hv]
    simp only [z', if_true, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_neg (Finset.ne_of_mem_erase hx)]
  have hz1' : ∑ x ∈ s, z' x = 1 := by
    rw [← Finset.add_sum_erase s _ hv, ← hz1]
    simp only [z', if_true, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_neg (Finset.ne_of_mem_erase hx)]
  have key : ∀ x ∈ s, α * w x + β * u x - z' x = 0 := by
    have hli := (affineIndependent_iff (k := ℝ) (p := ((↑) : s → E))).1 hs Finset.univ
      (fun x => α * w x + β * u x - z' x) ?_ ?_
    · intro x hx
      exact hli ⟨x, hx⟩ (Finset.mem_univ _)
    · rw [Finset.sum_coe_sort s (fun x => α * w x + β * u x - z' x), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hu1, hz1']
      linarith
    · rw [Finset.sum_coe_sort s (fun x => (α * w x + β * u x - z' x) • x)]
      simp only [sub_smul, add_smul, mul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum]
      rw [hwp, hua, ← hz' id, hzq, sub_self]
  have hwv : w v = 0 := by
    have h := key v hv
    simp only [z', if_true, sub_zero] at h
    have h1 := hw0 v hv
    have h2 := mul_nonneg hβ (hu0 v hv)
    nlinarith
  rw [Finset.mem_convexHull']
  refine ⟨w, fun y hy => hw0 y (Finset.mem_of_mem_erase hy), ?_, ?_⟩
  · rw [← hw1, ← Finset.add_sum_erase s _ hv, hwv, zero_add]
  · rw [← hwp, ← Finset.add_sum_erase s _ hv, hwv, zero_smul, zero_add]

theorem star_convex {v : E} {s : Finset E} (hs : s ∈ K.faces) {p a : E}
    (hp : p ∈ star K v) (hps : p ∈ convexHull ℝ (s : Set E))
    (ha : a ∈ star K v) (has : a ∈ convexHull ℝ (s : Set E))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α • p + β • a ∈ star K v := by
  have hqs : α • p + β • a ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _) hps has hα hβ hαβ
  refine ⟨K.convexHull_subset_space hs hqs, fun t ht hvt hqt => ?_⟩
  obtain ⟨-, h2⟩ := inter_face hs ht hqs hqt
  have h3 : α • p + β • a ∈ convexHull ℝ ((s.erase v : Finset E) : Set E) := by
    refine convexHull_mono ?_ h2
    intro x hx
    rw [Finset.mem_coe, Finset.mem_inter] at hx
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun h => hvt (h ▸ hx.2), hx.1⟩
  have fin : ∀ q ∈ star K v, q ∉ convexHull ℝ ((s.erase v : Finset E) : Set E) := by
    intro q hq hq'
    have hne : (s.erase v).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hq'
      simp at hq'
    exact hq.2 _ (K.down_closed hs (Finset.erase_subset _ _) hne) (by simp) hq'
  rcases hα.eq_or_lt with h0 | h0
  · have hβ1 : β = 1 := by linarith
    rw [← h0, hβ1, zero_smul, one_smul, zero_add] at h3
    exact fin a ha h3
  · exact fin p hp (extreme_facet (K.indep hs) hps has h0 hβ hαβ h3)

theorem self_mem_star {v : E} (hv : {v} ∈ K.faces) : v ∈ star K v := by
  refine ⟨K.subset_space hv (by simp), fun s hs hvs hq => ?_⟩
  obtain ⟨h1, h2⟩ := inter_face hv hs (by simp) hq
  obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces h1
  rw [Finset.mem_inter, Finset.mem_singleton] at hx
  exact hvs (hx.1 ▸ hx.2)

/-- points of an open edge are in the star of its ends -/
theorem openEdge_mem_star {v w : E} (h : ({v, w} : Finset E) ∈ K.faces) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1) : α • v + β • w ∈ star K v := by
  have hv : {v} ∈ K.faces := K.down_closed h (by simp) (by simp)
  have hvh : v ∈ convexHull ℝ (({v, w} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  have hwh : w ∈ convexHull ℝ (({v, w} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  have hqs : α • v + β • w ∈ convexHull ℝ (({v, w} : Finset E) : Set E) :=
    (convex_convexHull ℝ _) hvh hwh hα.le hβ hαβ
  refine ⟨K.convexHull_subset_space h hqs, fun t ht hvt hqt => ?_⟩
  obtain ⟨-, h2⟩ := inter_face h ht hqs hqt
  have h3 : α • v + β • w ∈ convexHull ℝ ((({v, w} : Finset E).erase v : Finset E) : Set E) := by
    refine convexHull_mono ?_ h2
    intro x hx
    rw [Finset.mem_coe, Finset.mem_inter] at hx
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun h => hvt (h ▸ hx.2), hx.1⟩
  have h4 := extreme_facet (K.indep h) hvh hwh hα hβ hαβ h3
  have hne : (({v, w} : Finset E).erase v).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at h4
    simp at h4
  exact (self_mem_star hv).2 _ (K.down_closed h (Finset.erase_subset _ _) hne) (by simp) h4

theorem star_starConvex {v : E} (hv : {v} ∈ K.faces) : StarConvex ℝ v (star K v) := by
  intro p hp α β hα hβ hαβ
  obtain ⟨s, hs, hps⟩ := K.mem_space_iff.1 hp.1
  exact star_convex hs (self_mem_star hv) (subset_convexHull ℝ _ (mem_of_star hp hs hps)) hp hps
    hα hβ hαβ

theorem edge_starConvex {v w : E} (h : ({v, w} : Finset E) ∈ K.faces) :
    StarConvex ℝ ((1/2 : ℝ) • v + (1/2 : ℝ) • w) (star K v ∩ star K w) := by
  rintro p ⟨hp, hp'⟩ α β hα hβ hαβ
  obtain ⟨s, hs, hps⟩ := K.mem_space_iff.1 hp.1
  have hvs := subset_convexHull ℝ (s : Set E) (mem_of_star hp hs hps)
  have hws := subset_convexHull ℝ (s : Set E) (mem_of_star hp' hs hps)
  have hm : (1/2 : ℝ) • v + (1/2 : ℝ) • w ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _) hvs hws (by norm_num) (by norm_num) (by norm_num)
  refine ⟨star_convex hs (openEdge_mem_star h (by norm_num) (by norm_num) (by norm_num)) hm hp hps
    hα hβ hαβ, star_convex hs ?_ hm hp' hps hα hβ hαβ⟩
  rw [add_comm]
  exact openEdge_mem_star (by rwa [Finset.pair_comm]) (by norm_num) (by norm_num) (by norm_num)

theorem mid_mem {v w : E} (h : ({v, w} : Finset E) ∈ K.faces) :
    (1/2 : ℝ) • v + (1/2 : ℝ) • w ∈ star K v ∩ star K w := by
  refine ⟨openEdge_mem_star h (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [add_comm]
  exact openEdge_mem_star (by rwa [Finset.pair_comm]) (by norm_num) (by norm_num) (by norm_num)

theorem face_of_stars {v w : E} (h : (star K v ∩ star K w).Nonempty) :
    ({v, w} : Finset E) ∈ K.faces := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨s, hs, hps⟩ := K.mem_space_iff.1 hp.1
  refine K.down_closed hs ?_ (by simp)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [mem_of_star hp hs hps, mem_of_star hp' hs hps]

theorem edge_preconnected (v w : E) : IsPreconnected (star K v ∩ star K w) := by
  rcases (star K v ∩ star K w).eq_empty_or_nonempty with h | h
  · rw [h]; exact isPreconnected_empty
  · have hf := face_of_stars h
    exact ((edge_starConvex hf).isPathConnected (mid_mem hf)).isConnected.isPreconnected

end

/-- in a surface, small punctured neighbourhoods are connected -/
theorem punct {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (p : S) (U : Set S) (hU : IsOpen U) (hp : p ∈ U) :
    ∃ N : Set S, N ⊆ U \ {p} ∧ N.Nonempty ∧ IsPreconnected N ∧ insert p N ∈ 𝓝 p := by
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) p
  have hps : p ∈ e.source := mem_chart_source _ p
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  have hpV : e p ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hps, by rw [mem_preimage, e.left_inv hps]; exact hp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV _ hpV
  let u := OpenPartialHomeomorph.univBall (e p) r
  have hu0 : u 0 = e p := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = Metric.ball (e p) r := OpenPartialHomeomorph.univBall_target _ hr
  have humem : ∀ x, u x ∈ Metric.ball (e p) r := fun x => by
    rw [← hut]; exact u.map_source (by rw [hus]; trivial)
  have hucont : Continuous u := OpenPartialHomeomorph.continuous_univBall _ _
  have hcont : Continuous fun x => e.symm (u x) := by
    refine e.symm.continuousOn.comp_continuous hucont fun x => ?_
    exact (hball (humem x)).1
  have hinj : ∀ x, e.symm (u x) = p → x = 0 := by
    intro x hx
    have h1 : u x = e p := by rw [← hx, e.right_inv (hball (humem x)).1]
    rw [← hu0] at h1
    exact u.injOn (by rw [hus]; trivial) (by rw [hus]; trivial) h1
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp
  have hconn := isConnected_compl_singleton_of_one_lt_rank hrank (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨(fun x => e.symm (u x)) '' {0}ᶜ, ?_, hconn.nonempty.image _,
    hconn.isPreconnected.image _ hcont.continuousOn, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hball (humem x)).2, fun h => hx (hinj x h)⟩
  · have h1 : e.source ∩ e ⁻¹' Metric.ball (e p) r ∈ 𝓝 p :=
      (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨hps, Metric.mem_ball_self hr⟩
    filter_upwards [h1] with y hy
    have hy2 : e y ∈ u.target := by rw [hut]; exact hy.2
    by_cases h0 : u.symm (e y) = 0
    · left
      have h2 : e y = e p := by rw [← hu0, ← h0, u.right_inv hy2]
      exact e.injOn hy.1 hps h2
    · right
      exact ⟨u.symm (e y), h0, by simp only [u.right_inv hy2, e.left_inv hy.1]⟩

open scoped Classical in
section
variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Geometry.SimplicialComplex ℝ E}

theorem star_punct (h : K.space ≃ₜ S) {q : E} {A O : Set E} (hO : IsOpen O)
    (hA : A = O ∩ K.space) (hq : q ∈ A) (hst : StarConvex ℝ q A) :
    (A \ {q}).Nonempty ∧ IsPreconnected (A \ {q}) := by
  have hqK : q ∈ K.space := (hA ▸ hq : q ∈ O ∩ K.space).2
  have hqO : q ∈ O := (hA ▸ hq : q ∈ O ∩ K.space).1
  let f : S → E := fun s => (h.symm s).1
  have hf : Continuous f := continuous_subtype_val.comp h.symm.continuous
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := punct (h ⟨q, hqK⟩) (f ⁻¹' O) (hO.preimage hf)
    (by simp only [f, mem_preimage, h.symm_apply_apply]; exact hqO)
  have hsub : f '' N ⊆ A \ {q} := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, fun hsq => (hN1 hs).2 ?_⟩
    · rw [hA]; exact ⟨(hN1 hs).1, (h.symm s).2⟩
    · have : h.symm s = ⟨q, hqK⟩ := Subtype.ext hsq
      rw [mem_singleton_iff, ← this, h.apply_symm_apply]
  have hpre : IsPreconnected (f '' N) := hN3.image _ hf.continuousOn
  obtain ⟨x0, hx0⟩ := hN2.image f
  refine ⟨⟨x0, hsub hx0⟩, isPreconnected_of_forall x0 ?_⟩
  rintro a ⟨haA, haq⟩
  have hnb : h ⁻¹' (insert (h ⟨q, hqK⟩) N) ∈ 𝓝 (⟨q, hqK⟩ : K.space) :=
    h.continuous.continuousAt.preimage_mem_nhds hN4
  rw [mem_nhds_subtype] at hnb
  obtain ⟨u, hu, huN⟩ := hnb
  let g : ℝ → E := fun t => (1 - t) • q + t • a
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = q := by simp [g]
  have hg1 : g 1 = a := by simp [g]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ u := by
    have : Filter.Tendsto g (𝓝[>] 0) (𝓝 q) := by
      have := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hg0] at this
    exact this hu
  obtain ⟨t, htu, ht0, ht1⟩ := (hev.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hgA : ∀ τ ∈ Icc t 1, g τ ∈ A \ {q} := by
    intro τ hτ
    refine ⟨hst haA (by linarith [hτ.2]) (by linarith [hτ.1]) (by ring), fun hh => haq ?_⟩
    have h1 : τ • (a - q) = 0 := by
      have h2 : g τ = q := hh
      have h3 : g τ = q + τ • (a - q) := by simp only [g]; module
      rw [h3] at h2
      simpa using h2
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith [hτ.1]
    · exact sub_eq_zero.1 h2
  have hgt := hgA t ⟨le_rfl, ht1.le⟩
  have hgtN : g t ∈ f '' N := by
    have hgK : g t ∈ K.space := (hA ▸ hgt.1 : g t ∈ O ∩ K.space).2
    rcases huN (show (⟨g t, hgK⟩ : K.space) ∈ Subtype.val ⁻¹' u from htu) with h1 | h1
    · exact (hgt.2 (congrArg Subtype.val (h.injective h1))).elim
    · exact ⟨_, h1, by simp only [f, h.symm_apply_apply]⟩
  refine ⟨f '' N ∪ g '' Icc t 1, union_subset hsub ?_, Or.inl hx0,
    Or.inr ⟨1, ⟨ht1.le, le_rfl⟩, hg1⟩, ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact hgA τ hτ
  · exact IsPreconnected.union (g t) hgtN ⟨t, ⟨le_rfl, ht1.le⟩, rfl⟩ hpre
      (isPreconnected_Icc.image _ hg.continuousOn)

theorem exists_edge (h : K.space ≃ₜ S) (hK : K.faces.Finite) {v : E} (hv : {v} ∈ K.faces) :
    ∃ w, w ≠ v ∧ ({v, w} : Finset E) ∈ K.faces := by
  obtain ⟨O, hO, hA⟩ := star_open hK v
  obtain ⟨⟨r, hr, hrv⟩, -⟩ := star_punct h hO hA (self_mem_star hv) (star_starConvex hv)
  obtain ⟨s, hs, hrs⟩ := K.mem_space_iff.1 hr.1
  have hvs := mem_of_star hr hs hrs
  have : ∃ w ∈ s, w ≠ v := by
    by_contra hcon
    push Not at hcon
    have : s = {v} := by
      ext x; rw [Finset.mem_singleton]; exact ⟨hcon x, fun h => h ▸ hvs⟩
    rw [this] at hrs
    simp at hrs
    exact hrv hrs
  obtain ⟨w, hw, hwv⟩ := this
  refine ⟨w, hwv, K.down_closed hs ?_ (by simp)⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [hvs, hw]

theorem exists_triangle (h : K.space ≃ₜ S) (hK : K.faces.Finite) {v w : E} (hvw : v ≠ w)
    (he : ({v, w} : Finset E) ∈ K.faces) :
    ∃ u, u ≠ v ∧ u ≠ w ∧ ({v, w, u} : Finset E) ∈ K.faces := by
  by_contra hcon
  push Not at hcon
  have hface : ∀ s ∈ K.faces, v ∈ s → w ∈ s → s = {v, w} := by
    intro s hs hvs hws
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => by rcases hx with rfl | rfl <;> assumption⟩
    by_contra hne
    push Not at hne
    refine hcon x hne.1 hne.2 (K.down_closed hs ?_ (by simp))
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  obtain ⟨O, hO, hA⟩ := star_open hK v
  obtain ⟨O', hO', hA'⟩ := star_open hK w
  let m : E := (1/2 : ℝ) • v + (1/2 : ℝ) • w
  have hAA : star K v ∩ star K w = (O ∩ O') ∩ K.space := by
    rw [hA, hA']; ext x; simp only [mem_inter_iff]; tauto
  obtain ⟨-, hpre⟩ := star_punct h (hO.inter hO') hAA (mid_mem he) (edge_starConvex he)
  have hcl : ∀ x y : E, IsClosed (segment ℝ x y) := fun x y => by
    rw [← convexHull_pair]
    exact ((Set.toFinite {x, y}).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hsub0 : v - w ≠ 0 := sub_ne_zero.2 hvw
  have hpt : ∀ α : ℝ, 0 < α → α < 1 → α ≠ 1/2 →
      α • v + (1 - α) • w ∈ (star K v ∩ star K w) \ {m} := by
    intro α h0 h1 h2
    refine ⟨⟨openEdge_mem_star he h0 (by linarith) (by ring), ?_⟩, fun hm => h2 ?_⟩
    · rw [add_comm]
      exact openEdge_mem_star (by rwa [Finset.pair_comm]) (by linarith) h0.le (by ring)
    · have h3 : (α - 1/2) • (v - w) = 0 := by
        have h4 : α • v + (1 - α) • w = m := hm
        have h5 : (α - 1/2) • (v - w) = (α • v + (1 - α) • w) - m := by simp only [m]; module
        rw [h5, h4, sub_self]
      rcases smul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact (hsub0 h4).elim
  refine absurd (isPreconnected_closed_iff.1 hpre (segment ℝ v m) (segment ℝ m w)
    (hcl _ _) (hcl _ _) ?_ ?_ ?_) ?_
  rotate_right
  · rintro ⟨x, hx, hx1, hx2⟩
    obtain ⟨a, b, ha, hb, hab, h1⟩ := hx1
    obtain ⟨c, d, hc, hd, hcd, h2⟩ := hx2
    have hb' : b = 1 - a := by linarith
    have hd' : d = 1 - c := by linarith
    subst hb' hd'
    have h3 : ((1 + a) / 2 - c / 2) • (v - w) = 0 := by
      have h5 : ((1 + a) / 2 - c / 2) • (v - w) = (a • v + (1 - a) • m) - (c • m + (1 - c) • w) := by
        simp only [m]; module
      rw [h5, h1, h2, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · have ha0 : a = 0 := by linarith
      subst ha0
      apply hx.2
      rw [← h1]; simp [m]
    · exact hsub0 h4
  · rintro x ⟨⟨hxv, hxw⟩, -⟩
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.1 hxv.1
    rw [hface s hs (mem_of_star hxv hs hxs) (mem_of_star hxw hs hxs)] at hxs
    rw [Finset.coe_pair, convexHull_pair] at hxs
    obtain ⟨a, b, ha, hb, hab, h1⟩ := hxs
    have hb' : b = 1 - a := by linarith
    subst hb'
    rcases le_total (1/2) a with h2 | h2
    · left
      refine ⟨2 * a - 1, 2 - 2 * a, by linarith, by linarith, by ring, ?_⟩
      rw [← h1]; simp only [m]; module
    · right
      refine ⟨2 * a, 1 - 2 * a, by linarith, by linarith, by ring, ?_⟩
      rw [← h1]; simp only [m]; module
  · refine ⟨_, hpt (3/4) (by norm_num) (by norm_num) (by norm_num), 1/2, 1/2, by norm_num,
      by norm_num, by norm_num, ?_⟩
    simp only [m]; module
  · refine ⟨_, hpt (1/4) (by norm_num) (by norm_num) (by norm_num), 1/2, 1/2, by norm_num,
      by norm_num, by norm_num, ?_⟩
    simp only [m]; module

theorem link_connected (h : K.space ≃ₜ S) (hK : K.faces.Finite)
    (h3 : ∀ s ∈ K.faces, s.card ≤ 3) {v : E} (hv : {v} ∈ K.faces) (p : Finset E → Prop)
    (hp : ∀ s ∈ K.faces, ∀ t ∈ K.faces, s.card = 3 → t.card = 3 → v ∈ s → v ∈ t →
      (∃ w, w ≠ v ∧ w ∈ s ∧ w ∈ t) → p s → p t)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hs3 : s.card = 3) (ht3 : t.card = 3)
    (hvs : v ∈ s) (hvt : v ∈ t) (hps : p s) : p t := by
  by_contra hpt
  obtain ⟨O, hO, hA⟩ := star_open hK v
  obtain ⟨-, hpre⟩ := star_punct h hO hA (self_mem_star hv) (star_starConvex hv)
  have hcl : ∀ q : Finset E → Prop,
      IsClosed (⋃ s ∈ {s ∈ K.faces | s.card = 3 ∧ v ∈ s ∧ q s}, convexHull ℝ (s : Set E)) :=
    fun q => Set.Finite.isClosed_biUnion (hK.subset (Set.sep_subset _ _)) fun s _ =>
      (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hne : ∀ s ∈ K.faces, s.card = 3 → v ∈ s →
      ∃ r ∈ star K v \ {v}, r ∈ convexHull ℝ (s : Set E) := by
    intro s hs hs3 hvs
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) v
    have he : ({v, w} : Finset E) ∈ K.faces := by
      refine K.down_closed hs ?_ (by simp)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    refine ⟨(1/2 : ℝ) • v + (1/2 : ℝ) • w, ⟨(mid_mem he).1, fun hm => hwv ?_⟩, ?_⟩
    · have h1 : (1/2 : ℝ) • v + (1/2 : ℝ) • w = v := hm
      have h2 : (1/2 : ℝ) • (w - v) = 0 := by
        have h4 : (1/2 : ℝ) • (w - v) = ((1/2 : ℝ) • v + (1/2 : ℝ) • w) - v := by module
        rw [h4, h1, sub_self]
      rcases smul_eq_zero.1 h2 with h4 | h4
      · norm_num at h4
      · exact sub_eq_zero.1 h4
    · exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hvs) (subset_convexHull ℝ _ hw)
        (by norm_num) (by norm_num) (by norm_num)
  have mem : ∀ (q : Finset E → Prop) (x : E),
      x ∈ (⋃ s ∈ {s ∈ K.faces | s.card = 3 ∧ v ∈ s ∧ q s}, convexHull ℝ (s : Set E)) ↔
      ∃ s ∈ K.faces, s.card = 3 ∧ v ∈ s ∧ q s ∧ x ∈ convexHull ℝ (s : Set E) := by
    intro q x
    simp only [mem_iUnion, exists_prop, mem_sep_iff]
    constructor
    · rintro ⟨s, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨s, h1, h2, h3, h4, h5⟩
    · rintro ⟨s, h1, h2, h3, h4, h5⟩; exact ⟨s, ⟨h1, h2, h3, h4⟩, h5⟩
  refine absurd (isPreconnected_closed_iff.1 hpre _ _ (hcl p) (hcl fun s => ¬ p s)
    ?_ ?_ ?_) ?_
  rotate_right
  · rintro ⟨r, hr, hr1, hr2⟩
    rw [mem] at hr1 hr2
    obtain ⟨s', a1, a2, a3, a4, a5⟩ := hr1
    obtain ⟨t', b1, b2, b3, b4, b5⟩ := hr2
    obtain ⟨c1, c2⟩ := inter_face a1 b1 a5 b5
    refine b4 (hp s' a1 t' b1 a2 b2 a3 b3 ?_ a4)
    by_contra hcon
    push Not at hcon
    have : s' ∩ t' = {v} := by
      ext x; rw [Finset.mem_singleton, Finset.mem_inter]
      refine ⟨fun hx => ?_, fun hx => hx ▸ ⟨a3, b3⟩⟩
      by_contra hxv
      exact hcon x hxv hx.1 hx.2
    rw [this] at c2
    simp at c2
    exact hr.2 c2
  · rintro r ⟨hr, hrv⟩
    obtain ⟨s, hs, hrs⟩ := K.mem_space_iff.1 hr.1
    have hvs := mem_of_star hr hs hrs
    have h5 : ∃ s' ∈ K.faces, s'.card = 3 ∧ v ∈ s' ∧ r ∈ convexHull ℝ (s' : Set E) := by
      rcases (h3 s hs).eq_or_lt with h4 | h4
      · exact ⟨s, hs, h4, hvs, hrs⟩
      have : ∃ w ∈ s, w ≠ v := by
        by_contra hcon
        push Not at hcon
        have : s = {v} := by
          ext x; rw [Finset.mem_singleton]; exact ⟨hcon x, fun h => h ▸ hvs⟩
        rw [this] at hrs
        simp at hrs
        exact hrv hrs
      obtain ⟨w, hw, hwv⟩ := this
      have hsub : ({v, w} : Finset E) ⊆ s := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hseq : ({v, w} : Finset E) = s :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwv.symm]; omega)
      obtain ⟨u, hu1, hu2, hu⟩ := exists_triangle h hK hwv.symm (hseq ▸ hs)
      refine ⟨_, hu, ?_, by simp, convexHull_mono ?_ hrs⟩
      · rw [Finset.card_eq_three]; exact ⟨v, w, u, hwv.symm, hu1.symm, hu2.symm, rfl⟩
      · rw [← hseq]; intro x hx; simp at hx ⊢; tauto
    obtain ⟨s', c1, c2, c3, c4⟩ := h5
    by_cases hq : p s'
    · left; rw [mem]; exact ⟨s', c1, c2, c3, hq, c4⟩
    · right; rw [mem]; exact ⟨s', c1, c2, c3, hq, c4⟩
  · obtain ⟨r, hr, hr'⟩ := hne s hs hs3 hvs
    exact ⟨r, hr, (mem p r).2 ⟨s, hs, hs3, hvs, hps, hr'⟩⟩
  · obtain ⟨r, hr, hr'⟩ := hne t ht ht3 hvt
    exact ⟨r, hr, (mem _ r).2 ⟨t, ht, ht3, hvt, hpt, hr'⟩⟩

end
end HK

namespace HK
open OMA.S_arxiv_2104_02766_c2 OMA.S_arxiv_2104_02766_c2.Triangulation

open scoped Classical in
/-- a generic point of a simplex lies in the star of each of its vertices -/
theorem mem_star_of_face {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {s : Finset E} (h : s ∈ K.faces) {v a : E} (hvs : v ∈ s)
    (ha : a ∈ convexHull ℝ (s : Set E)) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1) : α • v + β • a ∈ star K v := by
  have hv : {v} ∈ K.faces := K.down_closed h (by simpa using hvs) (by simp)
  have hvh : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hvs
  have hqs : α • v + β • a ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _) hvh ha hα.le hβ hαβ
  refine ⟨K.convexHull_subset_space h hqs, fun t ht hvt hqt => ?_⟩
  obtain ⟨-, h2⟩ := inter_face h ht hqs hqt
  have h3 : α • v + β • a ∈ convexHull ℝ ((s.erase v : Finset E) : Set E) := by
    refine convexHull_mono ?_ h2
    intro x hx
    rw [Finset.mem_coe, Finset.mem_inter] at hx
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun h => hvt (h ▸ hx.2), hx.1⟩
  have h4 := extreme_facet (K.indep h) hvh ha hα hβ hαβ h3
  have hne : (s.erase v).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at h4
    simp at h4
  exact (self_mem_star hv).2 _ (K.down_closed h (Finset.erase_subset _ _) hne) (by simp) h4

section
variable {S : Type} [TopologicalSpace S]

/-- position of a point of `S` in the ambient space -/
def pos (T : Triangulation S) (p : S) : EuclideanSpace ℝ (Fin T.n) := (T.homeo.symm p).1

theorem pos_emb (T : Triangulation S) : IsEmbedding (pos T) :=
  IsEmbedding.subtypeVal.comp T.homeo.symm.isEmbedding

theorem pos_surj (T : Triangulation S) {q} (hq : q ∈ T.complex.space) : ∃ p, pos T p = q :=
  ⟨T.homeo ⟨q, hq⟩, by simp [pos]⟩

theorem pos_image (T : Triangulation S) {B : Set (EuclideanSpace ℝ (Fin T.n))}
    (hB : B ⊆ T.complex.space) : pos T '' (pos T ⁻¹' B) = B := by
  rw [image_preimage_eq_iff]
  intro q hq
  exact pos_surj T (hB hq)

/-- the cover of a surface by the open stars of a triangulation -/
def cov [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (T : Triangulation S) : Cover S where
  V := T.Vertex
  U v := pos T ⁻¹' star T.complex v.1
  isOpen v := by
    obtain ⟨O, hO, h⟩ := star_open T.finite_faces v.1
    have : pos T ⁻¹' star T.complex v.1 = pos T ⁻¹' O := by
      rw [h]; ext p
      exact ⟨fun h => h.1, fun h => ⟨h, (T.homeo.symm p).2⟩⟩
    rw [this]
    exact hO.preimage (pos_emb T).continuous
  cover p := by
    obtain ⟨v, hv, h⟩ := star_cover (T.homeo.symm p).2
    exact ⟨⟨v, hv⟩, h⟩
  sc v := by
    have h1 : pos T '' (pos T ⁻¹' star T.complex v.1) = star T.complex v.1 :=
      pos_image T fun q hq => hq.1
    have h2 : ContractibleSpace (star T.complex v.1) :=
      (star_starConvex v.2).contractibleSpace ⟨_, self_mem_star v.2⟩
    have h3 : ContractibleSpace (pos T ⁻¹' star T.complex v.1 : Set S) := by
      rw [((pos_emb T).homeomorphImage _).contractibleSpace_iff, h1]
      exact h2
    exact SimplyConnectedSpace.ofContractible _
  lpc v := by
    have _ : LocallyPathConnectedSpace S :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    obtain ⟨O, hO, h⟩ := star_open T.finite_faces v.1
    have : pos T ⁻¹' star T.complex v.1 = pos T ⁻¹' O := by
      rw [h]; ext p
      exact ⟨fun h => h.1, fun h => ⟨h, (T.homeo.symm p).2⟩⟩
    rw [this]
    exact (hO.preimage (pos_emb T).continuous).locallyPathConnectedSpace
  conn v w := by
    rw [← (pos_emb T).isInducing.isPreconnected_image, ← preimage_inter,
      pos_image T fun q hq => hq.1.1]
    exact edge_preconnected _ _

variable {T : Triangulation S}

/-- incidence of vertices and triangles -/
def On (v : T.Vertex) (P : T.Plaquette) : Prop := v = P.a ∨ v = P.b ∨ v = P.c

theorem edge_ext {s t : T.Edge} (h1 : s.src = t.src) (h2 : s.tgt = t.tgt) : s = t := by
  cases s; cases t; simp_all

theorem mem_boundary {P : T.Plaquette} {t : T.Edge} (h1 : On t.src P) (h2 : On t.tgt P) :
    t ∈ P.boundary := by
  have hlt := t.lt
  have hab := P.hab
  have hbc := P.hbc
  have hac := hab.trans hbc
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at hlt
  · exact (lt_irrefl _ hlt).elim
  · exact Or.inl (edge_ext h1 h2)
  · exact Or.inr (Or.inr (edge_ext h1 h2))
  · exact (lt_asymm hlt hab).elim
  · exact (lt_irrefl _ hlt).elim
  · exact Or.inr (Or.inl (edge_ext h1 h2))
  · exact (lt_asymm hlt hac).elim
  · exact (lt_asymm hlt hbc).elim
  · exact (lt_irrefl _ hlt).elim

theorem on_of_boundary {P : T.Plaquette} {t : T.Edge} (h : t ∈ P.boundary) :
    On t.src P ∧ On t.tgt P := by
  rcases h with rfl | rfl | h
  · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  · rw [mem_singleton_iff] at h
    subst h
    exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩

open scoped Classical in
/-- vertex set of a triangle -/
noncomputable def fs (P : T.Plaquette) : Finset (EuclideanSpace ℝ (Fin T.n)) :=
  {P.a.1, P.b.1, P.c.1}

theorem mem_fs {P : T.Plaquette} {v : T.Vertex} : v.1 ∈ fs P ↔ On v P := by
  simp [fs, On, Subtype.ext_iff]

theorem fs_card (P : T.Plaquette) : (fs P).card = 3 := by
  classical
  rw [fs, Finset.card_eq_three]
  exact ⟨_, _, _, fun h => P.hab.ne (Subtype.ext h),
    fun h => (P.hab.trans P.hbc).ne (Subtype.ext h), fun h => P.hbc.ne (Subtype.ext h), rfl⟩

theorem exists_fs {s} (hs : s ∈ T.complex.faces) (h3 : s.card = 3) :
    ∃ P : T.Plaquette, fs P = s := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h3
  have hx : {x} ∈ T.complex.faces := T.complex.down_closed hs (by simp) (by simp)
  have hy : {y} ∈ T.complex.faces := T.complex.down_closed hs (by simp) (by simp)
  have hz : {z} ∈ T.complex.faces := T.complex.down_closed hs (by simp) (by simp)
  have key : ∀ a b c : T.Vertex, a < b → b < c →
      ({a.1, b.1, c.1} : Finset (EuclideanSpace ℝ (Fin T.n))) = {x, y, z} →
      ∃ P : T.Plaquette, fs P = {x, y, z} := by
    intro a b c hab hbc h
    exact ⟨⟨a, b, c, hab, hbc, by rw [h]; exact hs⟩, h⟩
  let x' : T.Vertex := ⟨x, hx⟩
  let y' : T.Vertex := ⟨y, hy⟩
  let z' : T.Vertex := ⟨z, hz⟩
  have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
  have hxz' : x' ≠ z' := fun h => hxz (congrArg Subtype.val h)
  have hyz' : y' ≠ z' := fun h => hyz (congrArg Subtype.val h)
  rcases lt_or_gt_of_ne hxy' with h1 | h1 <;> rcases lt_or_gt_of_ne hxz' with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz' with h4 | h4
  · exact key x' y' z' h1 h4 rfl
  · exact key x' z' y' h2 h4 (by ext q; simp [x', y', z']; tauto)
  · exact (lt_asymm (h1.trans h4) h2).elim
  · exact key z' x' y' h2 h1 (by ext q; simp [x', y', z']; tauto)
  · exact key y' x' z' h1 h2 (by ext q; simp [x', y', z']; tauto)
  · exact (lt_asymm (h1.trans h2) h4).elim
  · exact key y' z' x' h4 h2 (by ext q; simp [x', y', z']; tauto)
  · exact key z' y' x' h4 h1 (by ext q; simp [x', y', z']; tauto)

end

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
variable {T : Triangulation S}

theorem exists_face3 {s} (hs : s ∈ T.complex.faces) :
    ∃ s' ∈ T.complex.faces, s'.card = 3 ∧ s ⊆ s' := by
  classical
  have two : ∀ v w, v ≠ w → ({v, w} : Finset (EuclideanSpace ℝ (Fin T.n))) ∈ T.complex.faces →
      ∃ s' ∈ T.complex.faces, s'.card = 3 ∧ ({v, w} : Finset _) ⊆ s' := by
    intro v w hvw h
    obtain ⟨u, h1, h2, h3⟩ := exists_triangle T.homeo T.finite_faces hvw (by convert h)
    refine ⟨_, h3, ?_, ?_⟩
    · rw [Finset.card_eq_three]; exact ⟨v, w, u, hvw, h1.symm, h2.symm, by ext; simp⟩
    · intro x hx; simp at hx ⊢; tauto
  have h1 := T.card_le s hs
  have h0 : 0 < s.card := Finset.card_pos.2 (T.complex.nonempty_of_mem_faces hs)
  interval_cases hc : s.card
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
    obtain ⟨w, hwv, hw⟩ := exists_edge T.homeo T.finite_faces hs
    obtain ⟨s', a, b, c⟩ := two v w hwv.symm (by convert hw)
    exact ⟨s', a, b, fun x hx => c (by simp at hx ⊢; tauto)⟩
  · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hc
    exact two v w hvw hs
  · exact ⟨s, hs, hc, Finset.Subset.refl _⟩

/-- every simplex lies in a triangle -/
theorem exists_plaq {s} (hs : s ∈ T.complex.faces) :
    ∃ P : T.Plaquette, ∀ v : T.Vertex, v.1 ∈ s → On v P := by
  obtain ⟨s', h1, h2, h3⟩ := exists_face3 hs
  obtain ⟨P, rfl⟩ := exists_fs h1 h2
  exact ⟨P, fun v hv => mem_fs.1 (h3 hv)⟩

theorem plaq_of_vertex (v : T.Vertex) : ∃ P : T.Plaquette, On v P := by
  obtain ⟨P, hP⟩ := exists_plaq v.2
  exact ⟨P, hP v (by simp)⟩

theorem plaq_of_three {u v w : T.Vertex}
    (h : ((cov T).U u ∩ (cov T).U v ∩ (cov T).U w).Nonempty) :
    ∃ P : T.Plaquette, On u P ∧ On v P ∧ On w P := by
  obtain ⟨p, ⟨hu, hv⟩, hw⟩ := h
  obtain ⟨s, hs, hps⟩ := T.complex.mem_space_iff.1 (T.homeo.symm p).2
  obtain ⟨P, hP⟩ := exists_plaq hs
  exact ⟨P, hP u (mem_of_star hu hs hps), hP v (mem_of_star hv hs hps),
    hP w (mem_of_star hw hs hps)⟩

theorem plaq_of_two {u v : T.Vertex} (h : ((cov T).U u ∩ (cov T).U v).Nonempty) :
    ∃ P : T.Plaquette, On u P ∧ On v P := by
  obtain ⟨P, h1, h2, -⟩ := plaq_of_three (w := v) (by
    obtain ⟨p, hp⟩ := h; exact ⟨p, hp, hp.2⟩)
  exact ⟨P, h1, h2⟩

theorem plaq_nonempty (P : T.Plaquette) :
    ((cov T).U P.a ∩ (cov T).U P.b ∩ (cov T).U P.c).Nonempty := by
  classical
  have ha : P.a.1 ∈ fs P := mem_fs.2 (Or.inl rfl)
  have hb : P.b.1 ∈ fs P := mem_fs.2 (Or.inr (Or.inl rfl))
  have hc : P.c.1 ∈ fs P := mem_fs.2 (Or.inr (Or.inr rfl))
  have hf : fs P ∈ T.complex.faces := P.mem
  have mid : ∀ x y, x ∈ fs P → y ∈ fs P →
      (1/2 : ℝ) • x + (1/2 : ℝ) • y ∈ convexHull ℝ (fs P : Set (EuclideanSpace ℝ (Fin T.n))) :=
    fun x y hx hy => (convex_convexHull ℝ _) (subset_convexHull ℝ _ hx)
      (subset_convexHull ℝ _ hy) (by norm_num) (by norm_num) (by norm_num)
  have h1 := mem_star_of_face hf ha (mid _ _ hb hc) (α := 1/3) (β := 2/3)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := mem_star_of_face hf hb (mid _ _ ha hc) (α := 1/3) (β := 2/3)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := mem_star_of_face hf hc (mid _ _ ha hb) (α := 1/3) (β := 2/3)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p, hp⟩ := pos_surj T h1.1
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · change pos T p ∈ star T.complex P.a.1; rw [hp]; exact h1
  · change pos T p ∈ star T.complex P.b.1; rw [hp]; convert h2 using 1; module
  · change pos T p ∈ star T.complex P.c.1; rw [hp]; convert h3 using 1; module

theorem on_nonempty {P : T.Plaquette} {u v : T.Vertex} (hu : On u P) (hv : On v P) :
    ((cov T).U u ∩ (cov T).U v).Nonempty := by
  obtain ⟨p, ⟨ha, hb⟩, hc⟩ := plaq_nonempty P
  have : ∀ w, On w P → p ∈ (cov T).U w := by
    rintro w (rfl | rfl | rfl) <;> assumption
  exact ⟨p, this u hu, this v hv⟩

theorem edge_nonempty (t : T.Edge) : ((cov T).U t.src ∩ (cov T).U t.tgt).Nonempty := by
  obtain ⟨P, hP⟩ := exists_plaq t.mem
  exact on_nonempty (hP t.src (by simp)) (hP t.tgt (by simp))

theorem edge_of_lt {P : T.Plaquette} {u v : T.Vertex} (hu : On u P) (hv : On v P) (h : u < v) :
    ∃ t : T.Edge, t.src = u ∧ t.tgt = v := by
  classical
  refine ⟨⟨u, v, h, T.complex.down_closed P.mem ?_ (by simp)⟩, rfl, rfl⟩
  have h1 := mem_fs.2 hu
  have h2 := mem_fs.2 hv
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · simpa [fs] using h1
  · simpa [fs] using h2

variable {G X : Type} [Group G] [Group X] [MulDistribMulAction G X]

/-- flat at all triangles and all edges -/
def FF (F : T.Colouring G X) : Prop := (∀ P, FlatAtPlaquette F P) ∧ ∀ t, FlatAtEdge F t

open scoped Classical in
/-- parallel transport between two vertices joined by an edge -/
noncomputable def gF (F : T.Colouring G X) (u v : T.Vertex) : G :=
  if h : ∃ t : T.Edge, t.src = u ∧ t.tgt = v then F.1 h.choose
  else if h : ∃ t : T.Edge, t.src = v ∧ t.tgt = u then (F.1 h.choose)⁻¹ else 1

theorem gF_edge (F : T.Colouring G X) (t : T.Edge) : gF F t.src t.tgt = F.1 t := by
  have h : ∃ s : T.Edge, s.src = t.src ∧ s.tgt = t.tgt := ⟨t, rfl, rfl⟩
  rw [gF, dif_pos h]
  exact congrArg F.1 (edge_ext h.choose_spec.1 h.choose_spec.2)

theorem gF_edge' (F : T.Colouring G X) (t : T.Edge) : gF F t.tgt t.src = (F.1 t)⁻¹ := by
  have h : ∃ s : T.Edge, s.src = t.src ∧ s.tgt = t.tgt := ⟨t, rfl, rfl⟩
  have h' : ¬ ∃ s : T.Edge, s.src = t.tgt ∧ s.tgt = t.src := by
    rintro ⟨s, h1, h2⟩
    have := s.lt
    rw [h1, h2] at this
    exact lt_asymm this t.lt
  rw [gF, dif_neg h', dif_pos h]
  exact congrArg (fun s => (F.1 s)⁻¹) (edge_ext h.choose_spec.1 h.choose_spec.2)

theorem gF_self (F : T.Colouring G X) (u : T.Vertex) : gF F u u = 1 := by
  have h' : ¬ ∃ s : T.Edge, s.src = u ∧ s.tgt = u := by
    rintro ⟨s, h1, h2⟩
    have := s.lt
    rw [h1, h2] at this
    exact lt_irrefl _ this
  rw [gF, dif_neg h', dif_neg h']

theorem gF_tri {F : T.Colouring G X} {P : T.Plaquette} (hF : FlatAtPlaquette F P)
    {u v : T.Vertex} (hu : On u P) (hv : On v P) :
    gF F u P.a = gF F u v * gF F v P.a := by
  have e1 := gF_edge F P.ab
  have e2 := gF_edge F P.bc
  have e3 := gF_edge F P.ac
  have e1' := gF_edge' F P.ab
  have e2' := gF_edge' F P.bc
  have e3' := gF_edge' F P.ac
  simp only [Plaquette.ab, Plaquette.bc, Plaquette.ac] at e1 e2 e3 e1' e2' e3'
  have hh : F.1 P.ac = F.1 P.ab * F.1 P.bc := by
    have := hF
    rw [FlatAtPlaquette, holBoundary, mul_inv_eq_one] at this
    exact this.symm
  simp only [Plaquette.ab, Plaquette.bc, Plaquette.ac] at hh
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp only [gF_self, e1, e2, e3, e1', e2', e3', hh] <;> group

theorem hol_eq {F : T.Colouring G X} {P : T.Plaquette} {t : T.Edge} (ht : t ∈ P.boundary) :
    (hol F P t)⁻¹ = gF F t.src P.a := by
  rcases ht with rfl | rfl | h
  · have : (P.ab).src = P.a := rfl
    rw [hol, if_pos this, this, gF_self, inv_one]
  · have : (P.bc).src ≠ P.a := P.hab.ne'
    rw [hol, if_neg this]
    exact (gF_edge' F P.ab).symm
  · rw [mem_singleton_iff] at h
    subst h
    have : (P.ac).src = P.a := rfl
    rw [hol, if_pos this, this, gF_self, inv_one]

/-- label of a triangle transported to one of its vertices -/
noncomputable def R (F : T.Colouring G X) (P : T.Plaquette) (v : T.Vertex) : X :=
  gF F v P.a • F.2 P

theorem R_step {F : T.Colouring G X} (hF : FF F) {P Q : T.Plaquette} {v w : T.Vertex}
    (hvw : v ≠ w) (h1 : On v P) (h2 : On w P) (h3 : On v Q) (h4 : On w Q) :
    R F P v = R F Q v := by
  have base : ∀ t : T.Edge, t ∈ P.boundary → t ∈ Q.boundary → R F P t.src = R F Q t.src := by
    intro t hP hQ
    have := hF.2 t P Q hP hQ
    rwa [hol_eq hP, hol_eq hQ] at this
  rcases lt_or_gt_of_ne hvw with h | h
  · obtain ⟨t, rfl, rfl⟩ := edge_of_lt h1 h2 h
    exact base t (mem_boundary h1 h2) (mem_boundary h3 h4)
  · obtain ⟨t, rfl, rfl⟩ := edge_of_lt h2 h1 h
    have := base t (mem_boundary h2 h1) (mem_boundary h4 h3)
    rw [R, R, gF_tri (hF.1 P) h1 h2, gF_tri (hF.1 Q) h3 h4, mul_smul, mul_smul]
    exact congrArg _ this

theorem other {P : T.Plaquette} {v : T.Vertex} (_hv : On v P) : ∃ w, v ≠ w ∧ On w P := by
  by_cases h : v = P.a
  · exact ⟨P.b, by rw [h]; exact P.hab.ne, Or.inr (Or.inl rfl)⟩
  · exact ⟨P.a, h, Or.inl rfl⟩

theorem R_const {F : T.Colouring G X} (hF : FF F) {P Q : T.Plaquette} {v : T.Vertex}
    (h1 : On v P) (h2 : On v Q) : R F P v = R F Q v := by
  classical
  have hfP : fs P ∈ T.complex.faces := P.mem
  have hfQ : fs Q ∈ T.complex.faces := Q.mem
  obtain ⟨Q', hQ', hR⟩ := link_connected T.homeo T.finite_faces T.card_le v.2
    (fun s => ∃ P' : T.Plaquette, fs P' = s ∧ R F P' v = R F P v) (by
      rintro s hs t ht hs3 ht3 hvs hvt ⟨w, hwv, hws, hwt⟩ ⟨P', rfl, hR⟩
      obtain ⟨Q', rfl⟩ := exists_fs ht ht3
      refine ⟨Q', rfl, ?_⟩
      rw [← hR]
      have hw : ({w} : Finset _) ∈ T.complex.faces :=
        T.complex.down_closed hs (by simpa using hws) (by simp)
      exact R_step hF (w := ⟨w, hw⟩) (fun h => hwv (congrArg Subtype.val h).symm)
        (mem_fs.1 hvt) (mem_fs.1 hwt) (mem_fs.1 hvs) (mem_fs.1 hws)) hfP hfQ (fs_card P) (fs_card Q)
    (mem_fs.2 h1) (mem_fs.2 h2) ⟨P, rfl, rfl⟩
  obtain ⟨w, hvw, hw⟩ := other h2
  have a1 : On v Q' := mem_fs.1 (by rw [hQ']; exact mem_fs.2 h2)
  have a2 : On w Q' := mem_fs.1 (by rw [hQ']; exact mem_fs.2 hw)
  rw [← hR]
  exact R_step hF hvw a1 a2 h2 hw

/-- a colouring and a cocycle on the cover by stars correspond to each other -/
def Rel (F : {F : T.Colouring G X // FF F}) (c : Coc (cov T) G X) : Prop :=
  (∀ t : T.Edge, F.1.1 t = c.g t.src t.tgt) ∧ ∀ P : T.Plaquette, F.1.2 P = c.x P.a

theorem rel_left (F : {F : T.Colouring G X // FF F}) : ∃ c : Coc (cov T) G X, Rel F c := by
  obtain ⟨F, hF⟩ := F
  choose pl hpl using (plaq_of_vertex (T := T))
  refine ⟨⟨fun u v => gF F u v, fun v => R F (pl v) v, ?_, ?_⟩, ?_, ?_⟩
  · intro u v w h
    obtain ⟨P, hu, hv, hw⟩ := plaq_of_three h
    have e1 := gF_tri (hF.1 P) hu hv
    have e2 := gF_tri (hF.1 P) hv hw
    have e3 := gF_tri (hF.1 P) hu hw
    have : gF F u v * gF F v w * gF F w P.a = gF F u w * gF F w P.a := by
      rw [mul_assoc, ← e2, ← e1, e3]
    exact mul_right_cancel this
  · intro u v h
    obtain ⟨P, hu, hv⟩ := plaq_of_two h
    change R F (pl u) u = gF F u v • R F (pl v) v
    rw [R_const hF (hpl u) hu, R_const hF (hpl v) hv]
    change gF F u P.a • F.2 P = gF F u v • gF F v P.a • F.2 P
    rw [← mul_smul, ← gF_tri (hF.1 P) hu hv]
  · intro t
    exact (gF_edge F t).symm
  · intro P
    change F.2 P = R F (pl P.a) P.a
    rw [R_const hF (hpl P.a) (Or.inl rfl : On P.a P)]
    change F.2 P = gF F P.a P.a • F.2 P
    rw [gF_self, one_smul]

theorem rel_right (c : Coc (cov T) G X) : ∃ F : {F : T.Colouring G X // FF F}, Rel F c := by
  refine ⟨⟨(fun t => c.g t.src t.tgt, fun P => c.x P.a), ?_, ?_⟩, fun t => rfl, fun P => rfl⟩
  · intro P
    change c.g P.a P.b * c.g P.b P.c * (c.g P.a P.c)⁻¹ = 1
    rw [c.coc _ _ _ (plaq_nonempty P), mul_inv_cancel]
  · have key : ∀ (t : T.Edge) (P : T.Plaquette), t ∈ P.boundary →
        (hol ((fun t => c.g t.src t.tgt, fun P => c.x P.a) : T.Colouring G X) P t)⁻¹ • c.x P.a
          = c.x t.src := by
      intro t P ht
      rcases ht with rfl | rfl | h
      · have : (P.ab).src = P.a := rfl
        rw [hol, if_pos this, this, inv_one, one_smul]
      · have : (P.bc).src ≠ P.a := P.hab.ne'
        rw [hol, if_neg this]
        change (c.g P.a P.b)⁻¹ • c.x P.a = c.x P.b
        rw [c.act P.a P.b (on_nonempty (Or.inl rfl) (Or.inr (Or.inl rfl))), inv_smul_smul]
      · rw [mem_singleton_iff] at h
        subst h
        have : (P.ac).src = P.a := rfl
        rw [hol, if_pos this, this, inv_one, one_smul]
    intro t P Q hP hQ
    exact (key t P hP).trans (key t Q hQ).symm

/-- gauge transformation by a function on the vertices -/
def gauge (a : T.Vertex → G) (F : T.Colouring G X) : T.Colouring G X :=
  (fun t => a t.src * F.1 t * (a t.tgt)⁻¹, fun P => a P.a • F.2 P)

theorem rel_congr {F F' : {F : T.Colouring G X // FF F}} {c c' : Coc (cov T) G X}
    (h : Rel F c) (h' : Rel F' c') : (∃ a : T.Vertex → G, F'.1 = gauge a F.1) ↔ c.Equiv c' := by
  constructor
  · rintro ⟨a, ha⟩
    have hg : ∀ u v : T.Vertex, ((cov T).U u ∩ (cov T).U v).Nonempty →
        c'.g u v = a u * c.g u v * (a v)⁻¹ := by
      have hlt : ∀ u v : T.Vertex, ((cov T).U u ∩ (cov T).U v).Nonempty → u < v →
          c'.g u v = a u * c.g u v * (a v)⁻¹ := by
        intro u v huv hlt
        obtain ⟨P, hu, hv⟩ := plaq_of_two huv
        obtain ⟨t, rfl, rfl⟩ := edge_of_lt hu hv hlt
        rw [← h.1 t, ← h'.1 t, ha]; rfl
      intro u v huv
      rcases lt_trichotomy (α := T.Vertex) u v with h1 | h1 | h1
      · exact hlt u v huv h1
      · subst h1
        rw [c.self (huv.mono inter_subset_left), c'.self (huv.mono inter_subset_left)]
        group
      · have hvu : ((cov T).U v ∩ (cov T).U u).Nonempty := by rwa [inter_comm]
        rw [c.symm hvu, c'.symm hvu, hlt v u hvu h1]
        group
    refine ⟨a, hg, fun u _ => ?_⟩
    obtain ⟨P, hP⟩ := plaq_of_vertex u
    have hn := on_nonempty hP (Or.inl rfl : On P.a P)
    rw [c.act u P.a hn, c'.act u P.a hn, hg u P.a hn, ← h.2 P, ← h'.2 P, ha]
    change _ • a P.a • F.1.2 P = _
    rw [← mul_smul, ← mul_smul]
    congr 1; group
  · rintro ⟨a, ha, hx⟩
    refine ⟨a, Prod.ext (funext fun t => ?_) (funext fun P => ?_)⟩
    · rw [h'.1 t, ha _ _ (edge_nonempty t), ← h.1 t]; rfl
    · rw [h'.2 P, hx _ ((plaq_nonempty P).mono fun p hp => hp.1.1), ← h.2 P]; rfl

theorem gauge_one (F : T.Colouring G X) : gauge 1 F = F := by
  refine Prod.ext (funext fun t => ?_) (funext fun P => ?_) <;> simp [gauge]

theorem gauge_mul (a b : T.Vertex → G) (F : T.Colouring G X) :
    gauge a (gauge b F) = gauge (a * b) F := by
  refine Prod.ext (funext fun t => ?_) (funext fun P => ?_)
  · simp only [gauge, Pi.mul_apply]; group
  · simp only [gauge, Pi.mul_apply, mul_smul]

theorem gauge_FF (a : T.Vertex → G) {F : T.Colouring G X} (hF : FF F) : FF (gauge a F) := by
  refine ⟨fun P => ?_, ?_⟩
  · have h := hF.1 P
    rw [FlatAtPlaquette, holBoundary] at h ⊢
    have : (gauge a F).1 P.ab * (gauge a F).1 P.bc * ((gauge a F).1 P.ac)⁻¹
        = a P.a * (F.1 P.ab * F.1 P.bc * (F.1 P.ac)⁻¹) * (a P.a)⁻¹ := by
      simp only [gauge, Plaquette.ab, Plaquette.bc, Plaquette.ac]; group
    rw [this, h]; group
  · have key : ∀ (t : T.Edge) (P : T.Plaquette), t ∈ P.boundary →
        (hol (gauge a F) P t)⁻¹ • (gauge a F).2 P = a t.src • (hol F P t)⁻¹ • F.2 P := by
      intro t P ht
      rcases ht with rfl | rfl | h
      · have : (P.ab).src = P.a := rfl
        rw [hol, hol, if_pos this, if_pos this, this]; simp [gauge]
      · have : (P.bc).src ≠ P.a := P.hab.ne'
        rw [hol, hol, if_neg this, if_neg this]
        simp only [gauge, Plaquette.ab, Plaquette.bc, ← mul_smul]
        congr 1; group
      · rw [mem_singleton_iff] at h
        subst h
        have : (P.ac).src = P.a := rfl
        rw [hol, hol, if_pos this, if_pos this, this]; simp [gauge]
    intro t P Q hP hQ
    rw [key t P hP, key t Q hQ, hF.2 t P Q hP hQ]

/-- gauge equivalence of fully flat colourings -/
def sF (T : Triangulation S) (G X : Type) [Group G] [Group X] [MulDistribMulAction G X] :
    Setoid {F : T.Colouring G X // FF F} where
  r F F' := ∃ a : T.Vertex → G, F'.1 = gauge a F.1
  iseqv := ⟨fun F => ⟨1, (gauge_one _).symm⟩,
    fun {F F'} ⟨a, h⟩ => ⟨a⁻¹, by rw [h, gauge_mul, inv_mul_cancel, gauge_one]⟩,
    fun {F F' F''} ⟨a, h⟩ ⟨b, h'⟩ => ⟨b * a, by rw [h', h, gauge_mul]⟩⟩

/-- equivalence of cocycles -/
def sC (C : Cover S) (G X : Type) [Group G] [MulAction G X] : Setoid (Coc C G X) where
  r := Coc.Equiv
  iseqv := by
    refine ⟨fun c => ⟨1, fun u v _ => by simp, fun u _ => by simp⟩, ?_, ?_⟩
    · rintro c d ⟨a, h1, h2⟩
      refine ⟨a⁻¹, fun u v h => ?_, fun u h => ?_⟩
      · rw [h1 u v h]; simp only [Pi.inv_apply]; group
      · rw [h2 u h]; simp
    · rintro c d e ⟨a, h1, h2⟩ ⟨b, h3, h4⟩
      refine ⟨b * a, fun u v h => ?_, fun u h => ?_⟩
      · rw [h3 u v h, h1 u v h]; simp only [Pi.mul_apply]; group
      · rw [h4 u h, h2 u h]; simp [mul_smul]

theorem classes_equiv (K L : Triangulation S) :
    Nonempty (Quotient (sF K G X) ≃ Quotient (sF L G X)) := by
  obtain ⟨e1⟩ := quot_equiv (sF K G X) (sC (cov K) G X) Rel rel_left rel_right
    fun F F' c c' h h' => rel_congr h h'
  obtain ⟨e2⟩ := quot_equiv (sC (cov K) G X) (sC (cov L) G X) Match
    (fun c => exists_match _ _ c)
    (fun d => by obtain ⟨c, hc⟩ := exists_match (cov L) (cov K) d; exact ⟨c, hc.symm⟩)
    fun c c' d d' h h' => ⟨match_congr h h', match_congr h.symm h'.symm⟩
  obtain ⟨e3⟩ := quot_equiv (sF L G X) (sC (cov L) G X) Rel rel_left rel_right
    fun F F' c c' h h' => rel_congr h h'
  exact ⟨(e1.trans e2).trans e3.symm⟩

/-! ### ground states -/

open scoped Classical in
theorem edgeProj_apply (t : T.Edge) (ψ : T.StateSpace G X) (F : T.Colouring G X) :
    edgeProj t ψ F = if FlatAtEdge F t then ψ F else 0 := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single F' c =>
    rw [edgeProj, Finsupp.linearCombination_single]
    by_cases h : F' = F
    · subst h; split_ifs <;> simp
    · split_ifs <;> simp [Finsupp.single_eq_of_ne' h]

open scoped Classical in
theorem plaquetteProj_apply (t : T.Plaquette) (ψ : T.StateSpace G X) (F : T.Colouring G X) :
    plaquetteProj t ψ F = if FlatAtPlaquette F t then ψ F else 0 := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single F' c =>
    rw [plaquetteProj, Finsupp.linearCombination_single]
    by_cases h : F' = F
    · subst h; split_ifs <;> simp
    · split_ifs <;> simp [Finsupp.single_eq_of_ne' h]

open scoped Classical in
theorem vertexAct_eq (v : T.Vertex) (g : G) (F : T.Colouring G X) :
    vertexAct v g F = gauge (Pi.mulSingle v g) F := by
  refine Prod.ext (funext fun t => ?_) (funext fun P => ?_)
  · have hne := t.lt.ne
    by_cases h1 : v = t.src
    · have h2 : ¬ t.tgt = v := fun h => hne (h1.symm.trans h.symm)
      simp only [vertexAct, gauge, Pi.mulSingle_apply, if_pos h1, if_pos h1.symm, if_neg h2]
      simp
    · have h1' : ¬ t.src = v := fun h => h1 h.symm
      by_cases h2 : v = t.tgt
      · simp only [vertexAct, gauge, Pi.mulSingle_apply, if_neg h1, if_neg h1', if_pos h2,
          if_pos h2.symm]
        simp
      · have h2' : ¬ t.tgt = v := fun h => h2 h.symm
        simp only [vertexAct, gauge, Pi.mulSingle_apply, if_neg h1, if_neg h1', if_neg h2,
          if_neg h2']
        simp
  · simp only [vertexAct, gauge, Pi.mulSingle_apply]
    by_cases h1 : v = P.a
    · rw [if_pos h1, if_pos h1.symm]
    · rw [if_neg h1, if_neg (fun h => h1 h.symm), one_smul]

theorem gauge_inj (a : T.Vertex → G) : Function.Injective (gauge a : T.Colouring G X → _) := by
  intro F F' h
  have := congrArg (gauge a⁻¹) h
  rwa [gauge_mul, gauge_mul, inv_mul_cancel, gauge_one, gauge_one] at this

open scoped Classical in
theorem vertexOp_apply (v : T.Vertex) (g : G) (ψ : T.StateSpace G X) (F : T.Colouring G X) :
    vertexOp v g ψ F = ψ (gauge (Pi.mulSingle v g⁻¹) F) := by
  have h1 : F = gauge (Pi.mulSingle v g) (gauge (Pi.mulSingle v g⁻¹) F) := by
    rw [gauge_mul, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one, gauge_one]
  have h2 : (vertexAct v g : T.Colouring G X → _) = gauge (Pi.mulSingle v g) :=
    funext fun F => vertexAct_eq v g F
  conv_lhs => rw [h1]
  rw [vertexOp, h2, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply (gauge_inj _)]

open scoped Classical in
theorem vertexProj_apply [Fintype G] (v : T.Vertex) (ψ : T.StateSpace G X)
    (F : T.Colouring G X) :
    vertexProj v ψ F = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ψ (gauge (Pi.mulSingle v g) F) := by
  rw [vertexProj, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, LinearMap.sum_apply,
    Finsupp.finset_sum_apply]
  congr 1
  simp only [vertexOp_apply]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => rfl

open scoped Classical in
theorem vertexProj_fixed [Fintype G] (v : T.Vertex) (ψ : T.StateSpace G X) :
    vertexProj v ψ = ψ ↔ ∀ g F, ψ (gauge (Pi.mulSingle v g) F) = ψ F := by
  constructor
  · intro h g F
    rw [← h, vertexProj_apply, vertexProj_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun g' => ?_
    rw [gauge_mul, ← Pi.mulSingle_mul]; rfl
  · intro h
    ext F
    rw [vertexProj_apply]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀, one_mul]
    exact_mod_cast Fintype.card_ne_zero

theorem vertex_finite (T : Triangulation S) : Finite T.Vertex := by
  have := T.finite_faces.to_subtype
  exact Finite.of_injective (fun v : T.Vertex => (⟨{v.1}, v.2⟩ : T.complex.faces)) fun v w h => by
    have := congrArg Subtype.val h
    exact Subtype.ext (Finset.singleton_injective this)

theorem gauge_fixed {ψ : T.StateSpace G X}
    (h : ∀ v : T.Vertex, ∀ g F, ψ (gauge (open scoped Classical in Pi.mulSingle v g) F) = ψ F)
    (a : T.Vertex → G) (F : T.Colouring G X) : ψ (gauge a F) = ψ F := by
  classical
  have := vertex_finite T
  have := Fintype.ofFinite T.Vertex
  have key : ∀ s : Finset T.Vertex, ∀ a : T.Vertex → G, (∀ v ∉ s, a v = 1) →
      ∀ F : T.Colouring G X, ψ (gauge a F) = ψ F := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a ha F
      have : a = 1 := funext fun v => ha v (by simp)
      rw [this, gauge_one]
    | insert v s hv ih =>
      intro a ha F
      have h1 : a = Pi.mulSingle v (a v) * Function.update a v 1 := by
        funext w
        by_cases hw : w = v
        · subst hw; simp
        · simp [hw]
      rw [h1, ← gauge_mul]
      have h2 := h v (a v) (gauge (Function.update a v 1) F)
      have h3 := ih (Function.update a v 1) (fun w hw => by
        by_cases hwv : w = v
        · subst hwv; simp
        · rw [Function.update_of_ne hwv]
          exact ha w (by simp [hwv, hw])) F
      rw [← h3, ← h2]
      try congr!
  exact key Finset.univ a (fun v hv => (hv (Finset.mem_univ v)).elim) F

theorem mem_gs [Fintype G] (ψ : T.StateSpace G X) :
    ψ ∈ T.groundStateSpace G X ↔
      (∀ a F, ψ (gauge a F) = ψ F) ∧ ∀ F, ψ F ≠ 0 → FF F := by
  classical
  have h0 : ψ ∈ T.groundStateSpace G X ↔ ((∀ v, vertexProj v ψ = ψ) ∧ ∀ t, edgeProj t ψ = ψ) ∧
      ∀ P, plaquetteProj P ψ = ψ := by
    simp [groundStateSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  rw [h0]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨gauge_fixed fun v g F => ?_, fun F hF => ⟨fun P => ?_, fun t => ?_⟩⟩
    · exact (vertexProj_fixed v ψ).1 (h1 v) g F
    · by_contra hP
      have := plaquetteProj_apply P ψ F
      rw [h3, if_neg hP] at this
      exact hF this
    · by_contra hP
      have := edgeProj_apply t ψ F
      rw [h2, if_neg hP] at this
      exact hF this
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun v => (vertexProj_fixed v ψ).2 fun g F => h1 _ F, fun t => ?_⟩, fun P => ?_⟩
    · ext F
      rw [edgeProj_apply]
      split_ifs with h
      · rfl
      · by_contra hne
        exact h ((h2 F (Ne.symm hne)).2 t)
    · ext F
      rw [plaquetteProj_apply]
      split_ifs with h
      · rfl
      · by_contra hne
        exact h ((h2 F (Ne.symm hne)).1 P)

theorem colouring_finite [Finite G] [Finite X] : Finite (T.Colouring G X) := by
  have := vertex_finite T
  have h1 : Finite T.Edge := Finite.of_injective (fun t => (t.src, t.tgt)) fun s t h =>
    edge_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h2 : Finite T.Plaquette := Finite.of_injective (fun P => (P.a, P.b, P.c)) fun P Q h => by
    cases P; cases Q; simp_all
  infer_instance

open scoped Classical in
/-- ground states are the functions on gauge classes of fully flat colourings -/
noncomputable def gsEquiv [Fintype G] [Finite X] :
    T.groundStateSpace G X ≃ₗ[ℂ] (Quotient (sF T G X) → ℂ) :=
  have _ : Finite (T.Colouring G X) := colouring_finite
  { toFun := fun ψ => Quotient.lift (fun F : {F : T.Colouring G X // FF F} => ψ.1 F.1) (by
      rintro F F' ⟨a, h⟩
      change ψ.1 F.1 = ψ.1 F'.1
      rw [h, ((mem_gs ψ.1).1 ψ.2).1])
    map_add' := fun ψ φ => by
      funext q
      induction q using Quotient.inductionOn with | h F => rfl
    map_smul' := fun c ψ => by
      funext q
      induction q using Quotient.inductionOn with | h F => rfl
    invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm
      (fun F => if h : FF F then f (Quotient.mk _ ⟨F, h⟩) else 0), by
        rw [mem_gs]
        refine ⟨fun a F => ?_, fun F hF => ?_⟩
        · simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
          by_cases h : FF F
          · rw [dif_pos h, dif_pos (gauge_FF a h)]
            congr 1
            exact (Quotient.sound ⟨a, rfl⟩ : (Quotient.mk (sF T G X) ⟨F, h⟩) = _).symm
          · have h' : ¬ FF (gauge a F) := fun h' => h (by
              have := gauge_FF a⁻¹ h'
              rwa [gauge_mul, inv_mul_cancel, gauge_one] at this)
            rw [dif_neg h, dif_neg h']
        · by_contra h
          apply hF
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, dif_neg h]⟩
    left_inv := fun ψ => by
      apply Subtype.ext
      ext F
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs with h
      · rfl
      · by_contra hne
        exact h (((mem_gs ψ.1).1 ψ.2).2 F (Ne.symm hne))
    right_inv := fun f => by
      funext q
      induction q using Quotient.inductionOn with
      | h F =>
        change (Finsupp.equivFunOnFinite.symm _ : T.Colouring G X →₀ ℂ) F.1 = _
        rw [Finsupp.equivFunOnFinite_symm_apply_apply, dif_pos F.2] }

end
end HK

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766_c2.main := by
  intro S _ _ G X _ _ _ _ _ K L
  obtain ⟨e⟩ := HK.classes_equiv (G := G) (X := X) K L
  exact ⟨(HK.gsEquiv.trans (LinearEquiv.funCongrLeft ℂ ℂ e.symm)).trans HK.gsEquiv.symm⟩
