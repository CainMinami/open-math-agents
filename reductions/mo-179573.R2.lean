import OMAStatements.S_mo_179573

-- Reduction mo-179573.R2 of DEF vs DIFF for projective bundles over $\mathbb{P}^3$
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_179573_R2

/-!
A finite obstruction to deformation equivalence

Use coordinate values of the complex fourfold. Intermediate charts need
not respect either projection. If local deformation stability holds, a
counterexample would produce a finite obstruction for each choice of
marking, patches and bounds. The obstruction consists of finitely many
equal-radius balls in a finite-dimensional space of chart values,
a finite list of additional samples and a positive tolerance. The endpoints
lie strictly on opposite sides. The approximate compatibility inequalities have no solution within
that tolerance of the boundary of the union of balls.

The local hypothesis concerns nearby structures on a compact manifold.
The global hypothesis only asks for one tuple of numbers for each finite
test. There is no compatibility requirement between different tests.
-/

open OMA.S_mo_179573 Set Filter Topology

/-- Local deformation stability in the chart topology. For equicontinuous
charts on fixed sources, finitely many values should suffice to force
membership in the deformation class of a given complex structure.
A possible route is to compare holomorphic transition maps on smaller
charts and then apply local Kuranishi theory. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A R : Atlas X) (c : X → ℝ), ComplexStructure A →
    (∀ i, (A i).source ⊆ (R i).source) →
    ∀ f : X → X → V, (∀ i x, x ∈ (A i).source → f i x = A i x) →
    ∀ᶠ g in 𝓝 f, ∀ B : Atlas X, ComplexStructure B →
      (∀ i, (B i).source = (A i).source) →
      (∀ i x, x ∈ (B i).source → g i x = B i x) →
      (∀ i x, x ∈ (B i).source → ∀ y, y ∈ (B i).source →
        dist (g i x) (g i y) ≤ c i * dist (R i x) (R i y)) →
      Relation.EqvGen Direct A B

/-- Choose a marking e, patches D, bounds c and m and finite sets S of
real coordinate changes, once for all tests. Sample the two endpoints at
the pairs in s. If a finite union of balls contains the first sample and
misses the second even after closing the balls, approximate the boundary
to any positive tolerance while passing the tests on a finite superset t.
Only the entries of p and L indexed by t matter. The bounds constrain
coordinate sizes, Lipschitz constants, errors from a real linear chart
and quadratic remainders with a complex linear part. -/
def H2 : Prop :=
  ∀ (B F : Type) [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [TopologicalSpace F] [T2Space F] [CompactSpace F]
    (u : B → Space 4) (v : F → Space 2), Projective u → Projective v →
    ∀ (U : B → OpenPartialHomeomorph B (Space 3)) (T : B → B → Frame)
      (A P : Atlas (B × F)), BundleFrames U T → Projectivizes u v T U A →
      Projectivizes u v (fun _ _ => 1) U P →
    let X := B × F
    ∃ (e : X ≃ₜ X) (D : X → Set X) (c : X → ℝ) (m : X → X → ℝ)
      (S : X → Finset (V ≃L[ℝ] V)),
      (∀ i, IsOpen (D i) ∧ i ∈ D i ∧ D i ⊆ (A i).source ∧ MapsTo e (D i) (P (e i)).source) ∧
      (∀ i, 0 < c i ∧ ∀ j, 0 < m i j) ∧
      ∀ (s : Finset {ix : X × X // ix.2 ∈ D ix.1}) (centers : Finset (s → V)) (r : ℝ),
      (∃ f ∈ centers, dist (fun i : s => A i.val.val.1 i.val.val.2) f < r) →
      (∀ f ∈ centers, r < dist (fun i : s => P (e i.val.val.1) (e i.val.val.2)) f) →
      ∀ t : Finset X, (∀ i : s, i.val.val.1 ∈ t ∧ i.val.val.2 ∈ t) →
      ∀ ε : ℝ, 0 < ε → ∃ (p : X → X → V) (L : X → X → X → V →L[ℂ] V),
        (∃ f ∈ centers, dist (fun i : s => p i.val.val.1 i.val.val.2) f < r + ε) ∧
        (∀ f ∈ centers, r < dist (fun i : s => p i.val.val.1 i.val.val.2) f + ε) ∧
        (∀ i ∈ t, ∀ x ∈ t, ‖p i x‖ < c i ∧ ∀ j ∈ t, ‖L i j x‖ < m i j) ∧
        ∀ i ∈ t, ∃ Q ∈ S i, ∀ x ∈ t, x ∈ D i → ∀ y ∈ t, y ∈ D i →
          let a := p i x
          let b := p i y
          dist a b < c i * dist (A i x) (A i y) + ε ∧
          ‖Q (b-a) - (A i y - A i x)‖ < 2⁻¹ * dist (A i y) (A i x) + ε ∧
          ∀ j ∈ t, x ∈ D j → y ∈ D j →
            ‖p j y - p j x - L i j x (b-a)‖ < m i j * dist b a ^ 2 + ε

-- Projective coordinate calculations adapted from the assigned reduction
-- mo-179573.R1 by @PythonProgrammer77, ProjectiveDeformation and ProjectivePlane.
variable {X : Type} [TopologicalSpace X]

lemma normalize {n : ℕ} (u : Space (n+1)) (i : Fin (n+1)) (hi : u i ≠ 0) :
    (i.insertNth (α := fun _ => ℂ) 1 (ratios u i)) = (u i)⁻¹ • u := by
  funext a
  induction a using Fin.succAboveCases i with
  | x => simp [hi]
  | p j => simp [ratios,div_eq_inv_mul]

lemma scale_ratios {n : ℕ} (u : Space (n+1)) (i : Fin (n+1)) {t : ℂ} (ht : t ≠ 0) :
    ratios (t • u) i = ratios u i := by
  funext j
  simp [ratios,mul_div_mul_left _ _ ht]

lemma coordinate {n : ℕ} (i : Fin n) (z : Space n) :
    AnalyticAt ℂ (fun w : Space n => w i) z :=
  (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).analyticAt z

lemma insert_analytic {n : ℕ} (i : Fin (n+1)) (z : Space n) :
    AnalyticAt ℂ (fun w : Space n =>
      (i.insertNth (α := fun _ => ℂ) 1 w : Space (n+1))) z := by
  rw [analyticAt_pi_iff]
  intro j
  induction j using Fin.succAboveCases i with
  | x => simp only [Fin.insertNth_apply_same];exact analyticAt_const
  | p j => simp only [Fin.insertNth_apply_succAbove];exact coordinate j _

lemma ratios_analytic {n : ℕ} (v : Space (n+1)) (i : Fin (n+1)) (hi : v i ≠ 0) :
    AnalyticAt ℂ (fun w : Space (n+1) => ratios w i) v := by
  unfold ratios
  rw [analyticAt_pi_iff]
  intro j
  exact (coordinate (i.succAbove j) v).div (coordinate i v) hi

lemma analytic_change {n : ℕ} {v : X → Space (n+1)}
    {i j : Fin (n+1)} {e f : OpenPartialHomeomorph X (Space n)}
    (he : ∀ x ∈ e.source, v x i ≠ 0 ∧ e x = ratios (v x) i)
    (hf : ∀ x ∈ f.source, v x j ≠ 0 ∧ f x = ratios (v x) j)
    (x : X) (h : x ∈ e.source) (h' : x ∈ f.source) :
    AnalyticAt ℂ (fun z => f (e.symm z)) (e x) := by
  let u := fun z : Space n => i.insertNth (α := fun _ => ℂ) 1 z
  have eu (a) (ha : a ∈ e.source) : u (e a) = (v a i)⁻¹ • v a := by
    rw [(he a ha).2]
    exact normalize _ _ (he a ha).1
  have hn : u (e x) j ≠ 0 := by
    rw [eu _ h, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (he _ h).1) (hf _ h').1
  have hd := (ratios_analytic _ j hn).comp (insert_analytic i (e x))
  apply hd.congr
  symm
  have ht := e.map_source h
  have hc := e.continuousAt_symm ht
  filter_upwards [e.open_target.mem_nhds ht, hc.preimage_mem_nhds
    (f.open_source.mem_nhds (show e.symm (e x) ∈ f.source by rwa [e.left_inv h]))] with z hz hz'
  change f (e.symm z) = ratios (u z) j
  rw [(hf _ hz').2,show u z = _ from
    (congrArg u (e.right_inv hz).symm).trans (eu _ (e.map_target hz))]
  exact (scale_ratios _ j (inv_ne_zero (he _ (e.map_target hz)).1)).symm


lemma product_atlas {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    {u : B → Space 4} {v : F → Space 2} {U : B → OpenPartialHomeomorph B (Space 3)}
    (hv : Projective v) (hc : ∀ i, i ∈ (U i).source)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j) :
    ∃ P : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U P := by
  have aux (y : F) : ∃ e : OpenPartialHomeomorph F (Space 1), y ∈ e.source ∧
      ∃ i, ∀ x ∈ e.source, v x i ≠ 0 ∧ e x = ratios (v x) i := by
    obtain ⟨i,hi⟩ : ∃ i, v y i ≠ 0 := by
      by_contra! bad
      exact hv.1 y (funext bad)
    obtain ⟨e,hs,_,he⟩ := hv.2 i
    refine ⟨e, by rwa [hs], i, fun x hx => ⟨?_,he x hx⟩⟩
    rwa [hs] at hx
  choose E hE k hk using aux
  let P : Atlas (B × F) := fun p => (U p.1).prod (E p.2)
  refine ⟨P, ⟨fun p => ⟨hc _, hE _⟩, ?_⟩, hu, ?_⟩
  · intro i j x h g
    obtain ⟨a,ha⟩ := hu i.1
    obtain ⟨b,hb⟩ := hu j.1
    have h₁ := (analytic_change ha hb x.1 h.1 g.1).differentiableAt
    have h₂ := (analytic_change (hk i.2) (hk j.2) x.2 h.2 g.2).differentiableAt
    have f₁ := h₁.comp (f := fun z : V => z.1) (P i x) differentiableAt_fst
    have f₂ := h₂.comp (f := fun z : V => z.2) (P i x) differentiableAt_snd
    exact f₁.prodMk f₂
  · intro i
    refine ⟨i.1,k i.2,fun p hp => ⟨hp.1,?_⟩⟩
    simp only [Matrix.one_mulVec]
    exact ⟨(hk _ _ hp.2).1,Prod.ext rfl (hk _ _ hp.2).2⟩

lemma restrict_equiv {A B : Atlas X} (ha : ComplexStructure A) (hb : ComplexStructure B)
    (e : X ≃ₜ X)
    (hm : ∀ i, MapsTo e (B i).source (A (e i)).source)
    (he : ∀ i x, x ∈ (B i).source → B i x = A (e i) (e x)) :
    Relation.EqvGen Direct A B := by
  let t : Disk := ⟨0, by simp⟩
  have : Nonempty Disk := ⟨t⟩
  have ho : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  let d : OpenPartialHomeomorph Disk ℂ :=
    ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have hd (s : Disk) : s ∈ d.source := Set.mem_univ _
  let W : FamilyCharts X := fun p => d.prod (A p.2)
  refine .rel _ _ ⟨W,t,t,⟨fun a => ⟨⟨hd _,ha.1 _⟩, fun _ _ => rfl⟩,?_⟩,
    ⟨ha,Homeomorph.refl _,?_⟩,⟨hb,e,?_⟩⟩
  · intro a b p hp hq
    have h₁ : DifferentiableAt ℂ (fun z : ℂ => d (d.symm z)) (d p.1) := by
      apply differentiableAt_id.congr_of_eventuallyEq
      filter_upwards [d.open_target.mem_nhds (d.map_source (hd p.1))] with z hz
      exact d.right_inv hz
    have h₂ := ha.2 a.2 b.2 p.2 hp.2 hq.2
    have f₁ := h₁.comp (f := fun z : ℂ × V => z.1) (W a p) differentiableAt_fst
    have f₂ := h₂.comp (f := fun z : ℂ × V => z.2) (W a p) differentiableAt_snd
    exact f₁.prodMk f₂
  · intro i a x hx hy
    exact ⟨ha.2 _ _ _ hx hy.2,ha.2 _ _ _ hy.2 hx⟩
  · intro i a x hx hy
    have hax : e x ∈ (A a.2).source := hy.2
    constructor
    · change DifferentiableAt ℂ (fun z => A a.2 (e ((B i).symm z))) (B i x)
      rw [he i x hx]
      apply (ha.2 (e i) a.2 (e x) (hm i hx) hax).congr_of_eventuallyEq
      rw [← he i x hx]
      filter_upwards [(B i).open_target.mem_nhds ((B i).map_source hx)] with z hz
      have hz' := (B i).map_target hz
      have hh : A (e i) (e ((B i).symm z)) = z :=
        (he i _ hz').symm.trans ((B i).right_inv hz)
      have hinv := (A (e i)).left_inv (hm i hz')
      rw [hh] at hinv
      rw [hinv]
    · change DifferentiableAt ℂ (fun z => B i (e.symm ((A a.2).symm z))) (A a.2 (e x))
      apply (ha.2 a.2 (e i) _ hax (hm i hx)).congr_of_eventuallyEq
      have hc := e.symm.continuous.continuousAt.comp
        ((A a.2).continuousAt_symm ((A a.2).map_source hax))
      have hs : (e.symm ∘ (A a.2).symm) (A a.2 (e x)) ∈ (B i).source := by
        simpa only [Function.comp_apply,(A a.2).left_inv hax,e.symm_apply_apply] using hx
      filter_upwards [hc.preimage_mem_nhds ((B i).open_source.mem_nhds hs)] with z hz
      change e.symm ((A a.2).symm z) ∈ (B i).source at hz
      rw [he i _ hz,e.apply_symm_apply]

-- The normalized map differs from the identity by a strict contraction.
lemma recover_chart (a : OpenPartialHomeomorph X V) {D : Set X} (ho : IsOpen D)
    (hs : D ⊆ a.source) (f : X → V) (Q : V ≃L[ℝ] V)
    (hq : ∀ x ∈ D, ∀ y ∈ D,
      ‖Q (f y - f x) - (a y - a x)‖ ≤ 2⁻¹ * dist (a y) (a x)) :
    ∃ b : OpenPartialHomeomorph X V, b.source = D ∧ ∀ x ∈ D, b x = f x := by
  let r := a.restrOpen D ho
  have hr : r.source = D := inter_eq_self_of_subset_right hs
  let g := fun z : V => Q (f (r.symm z))
  let I := ContinuousLinearEquiv.refl ℝ V
  have h : ApproximatesLinearOn g (I : V →L[ℝ] V) r.target (2⁻¹ : NNReal) := by
    intro z hz w hw
    have h₁ := r.map_target hz
    have h₂ := r.map_target hw
    rw [hr] at h₁ h₂
    have ht := hq _ h₂ _ h₁
    change ‖Q _ - (r (r.symm z) - r (r.symm w))‖ ≤ 2⁻¹ * dist (r (r.symm z)) (r (r.symm w)) at ht
    rw [map_sub, r.right_inv hz, r.right_inv hw,dist_eq_norm] at ht
    rw [NNReal.coe_inv,NNReal.coe_ofNat]
    exact ht
  have hc : (2⁻¹ : NNReal) < ‖(I.symm : V →L[ℝ] V)‖₊⁻¹ := by
    change (2⁻¹ : NNReal) < ‖ContinuousLinearMap.id ℝ V‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id]
    norm_num
  let b := ApproximatesLinearOn.toOpenPartialHomeomorph g (f' := I) r.target h
    (.inr hc) r.open_target
  refine ⟨(r.trans b).trans Q.symm.toHomeomorph.toOpenPartialHomeomorph, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source, ← hr]
    exact Set.ext fun x => ⟨fun hx => hx.1.1, fun hx => ⟨⟨hx,r.map_source hx⟩,Set.mem_univ _⟩⟩
  · intro x hx
    change Q.symm (Q (f (r.symm (r x)))) = f x
    rw [Q.symm_apply_apply,r.left_inv (by rwa [hr])]

lemma from_quadratic {f : V → V} {z : V} {L : V →L[ℂ] V} {M : ℝ}
    (h : ∀ᶠ w in 𝓝 z, ‖f w - f z - L (w-z)‖ ≤ M * dist w z ^ 2) :
    DifferentiableAt ℂ f z := by
  suffices HasFDerivAt f L z from this.differentiableAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun v : V => z + v) (𝓝 0) (𝓝 z) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := z)).add
      (show Tendsto (fun v : V => v) (𝓝 0) (𝓝 0) from tendsto_id)
  have ho : ∀ᶠ v : V in 𝓝 0, M * ‖v‖ < c :=
    (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).mem_nhds
      (by simpa using hc)
  filter_upwards [ht.eventually h, ho] with v hv hvc
  simp only [dist_eq_norm,add_sub_cancel_left] at hv
  rw [pow_two, ← mul_assoc] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right hvc.le (norm_nonneg _))

section CompactTest
variable {Y : Type} [TopologicalSpace Y]
  {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]

lemma force_open {K : Set Y} (hk : IsCompact K) {t : I → Set Y} (hc : ∀ i, IsClosed (t i))
    (ha : Antitone t) {U : Set Y} (ho : IsOpen U)
    (h : ∀ p ∈ K, (∀ i, p ∈ t i) → p ∈ U) :
    ∀ᶠ i in atTop, ∀ p ∈ K, p ∈ t i → p ∈ U := by
  suffices ∃ i, ∀ p ∈ K, p ∈ t i → p ∈ U by
    obtain ⟨i,hi⟩ := this
    filter_upwards [eventually_ge_atTop i] with j hj p hp ht
    exact hi p hp (ha hj ht)
  by_contra! bad
  have hn (u : Finset I) : ((K ∩ Uᶜ) ∩ ⋂ i ∈ u, t i).Nonempty := by
    obtain ⟨j,hj⟩ := u.exists_le
    obtain ⟨p,hp,ht,hu⟩ := bad j
    exact ⟨p,⟨hp,hu⟩,mem_iInter₂.mpr fun i hi => ha (hj i hi) ht⟩
  obtain ⟨p,⟨hp,hu⟩,ht⟩ := (hk.inter_right ho.isClosed_compl).inter_iInter_nonempty t hc hn
  exact hu (h p hp (mem_iInter.mp ht))

lemma closed_class {G : Set Y} (hg : IsClosed G) {C : Y → Prop}
    (hl : ∀ p ∈ G, ∀ᶠ q in 𝓝 p, q ∈ G → (C q ↔ C p)) :
    IsClosed {p | p ∈ G ∧ C p} := by
  rw [isClosed_iff_frequently]
  intro p hp
  have h := isClosed_iff_frequently.mp hg p (hp.mono fun _ h => h.1)
  obtain ⟨q,⟨hq,hc⟩,he⟩ := (hp.and_eventually (hl p h)).exists
  exact ⟨h,(he hq).mp hc⟩


lemma distance_cut {Z : Type} [MetricSpace Z] {U W : Set Z}
    (hu : IsCompact U) (hw : IsCompact W) (hn : U.Nonempty) (hn' : W.Nonempty)
    (hd : Disjoint U W) :
    ∃ (T : Finset Z) (r : ℝ), (∀ x ∈ U, ∃ f ∈ T, dist x f < r) ∧
      (∀ y ∈ W, ∀ f ∈ T, r < dist y f) := by
  classical
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hmin⟩ :=
    (hu.prod hw).exists_isMinOn (hn.prod hn') (continuous_fst.dist continuous_snd).continuousOn
  have hp : 0 < dist a b := dist_pos.mpr (by rintro rfl; exact Set.disjoint_left.mp hd ha hb)
  let r := dist a b / 2
  have hr : 0 < r := half_pos hp
  have hc : U ⊆ ⋃ x : U, Metric.ball (x : Z) r :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self hr⟩
  obtain ⟨s,hs⟩ := hu.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hc
  refine ⟨s.image Subtype.val,r,?_,?_⟩
  · intro x hx
    obtain ⟨f,hf,h⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨_,Finset.mem_image_of_mem _ hf,h⟩
  · intro y hy f hf
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
    rw [dist_comm]
    exact (half_lt_self hp).trans_le (hmin (show ((x : Z),y) ∈ U ×ˢ W from ⟨x.property,hy⟩))

-- Compact sets distinguished by coordinates are separated by finitely many of them.
lemma detect {J : Type} (E : J → Y → V) (he : ∀ j, Continuous (E j))
    {U W : Set Y} (hu : IsCompact U) (hw : IsCompact W) (hn : U.Nonempty) (hn' : W.Nonempty)
    (hd : ∀ x ∈ U, ∀ y ∈ W, (∀ j, E j x = E j y) → False) :
    ∃ (s : Finset J) (T : Finset (s → V)) (r : ℝ),
      (∀ x ∈ U, ∃ f ∈ T, dist (fun j : s => E j x) f < r) ∧
      (∀ y ∈ W, ∀ f ∈ T, r < dist (fun j : s => E j y) f) := by
  classical
  let t : Finset J → Set (Y × Y) := fun s => {p | ∀ j ∈ s, E j p.1 = E j p.2}
  have hc (s) : IsClosed (t s) := by
    simp only [t,ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((he j).comp continuous_fst) ((he j).comp continuous_snd)
  have ha : Antitone t := fun _ _ h _ hp j hj => hp j (h hj)
  have h := force_open (hu.prod hw) hc ha isOpen_empty
    (fun p hp ht => (hd p.1 hp.1 p.2 hp.2 (fun j => ht {j} j (by simp))).elim)
  obtain ⟨s,hs⟩ := h.exists
  let F : Y → s → V := fun x j => E j x
  have hf : Continuous F := continuous_pi fun j => he j
  have hdis : Disjoint (F '' U) (F '' W) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact hs (x,y) ⟨hx,hy⟩ (fun j hj => congrFun hyx.symm ⟨j,hj⟩)
  obtain ⟨T,r,hi,ho⟩ := distance_cut (hu.image hf) (hw.image hf)
    (hn.image F) (hn'.image F) hdis
  exact ⟨s,T,r,fun _ hx => hi _ (mem_image_of_mem F hx),
    fun _ hy => ho _ (mem_image_of_mem F hy)⟩

end CompactTest

lemma closed_all {Y : Type} [TopologicalSpace Y] {J : Sort*} {P : Y → J → Prop}
    (h : ∀ j, IsClosed {p | P p j}) : IsClosed {p | ∀ j, P p j} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

lemma closed_some {Y J : Type} [TopologicalSpace Y] {P : Y → J → Prop}
    (s : Finset J) (h : ∀ j ∈ s, IsClosed {p | P p j}) :
    IsClosed {p | ∃ j ∈ s, P p j} := by
  have hh : {p | ∃ j ∈ s, P p j} = ⋃ j ∈ s, {p | P p j} := by ext; simp
  rw [hh]
  exact isClosed_biUnion_finset h

-- A locally constant class label on the exact solutions would give a forbidden cut.
lemma no_barrier {Y J I : Type} [TopologicalSpace Y] [T2Space Y]
    [Preorder I] [Nonempty I] [IsDirectedOrder I] {K : Set Y} (hk : IsCompact K)
    {t : I → Set Y} (hc : ∀ i, IsClosed (t i)) (ha : Antitone t)
    (E : J → Y → V) (he : ∀ j, Continuous (E j)) (a b : Y)
    (hit : ∀ (s : Finset J) (T : Finset (s → V)) (r : ℝ),
      (∃ f ∈ T, dist (fun j : s => E j a) f < r) →
      (∀ f ∈ T, r < dist (fun j : s => E j b) f) →
      ∀ i, ∃ p ∈ K, p ∈ t i ∧
        (∃ f ∈ T, dist (fun j : s => E j p) f ≤ r) ∧
        (∀ f ∈ T, r ≤ dist (fun j : s => E j p) f))
    (C : Y → Prop)
    (hl : ∀ p ∈ K ∩ ⋂ i, t i, ∀ᶠ q in 𝓝 p, q ∈ K ∩ ⋂ i, t i → (C q ↔ C p))
    (hd : ∀ p ∈ insert a {x | x ∈ K ∩ ⋂ i, t i ∧ C x},
      ∀ q ∈ insert b {x | x ∈ K ∩ ⋂ i, t i ∧ ¬ C x}, (∀ j, E j p = E j q) → False) :
    False := by
  classical
  let G := K ∩ ⋂ i, t i
  have hg : IsCompact G := hk.inter_right (isClosed_iInter hc)
  have hp : IsCompact {p | p ∈ G ∧ C p} :=
    hg.of_isClosed_subset (closed_class hg.isClosed hl) (fun _ h => h.1)
  have hn : IsCompact {p | p ∈ G ∧ ¬ C p} := by
    refine hg.of_isClosed_subset (closed_class hg.isClosed ?_) (fun _ h => h.1)
    intro p h
    filter_upwards [hl p h] with q hq h'
    exact not_congr (hq h')
  obtain ⟨s,T,r,hi,ho⟩ := detect E he (hp.insert a) (hn.insert b)
    (insert_nonempty _ _) (insert_nonempty _ _) hd
  let F := fun (p : Y) (j : s) => E j p
  have hf : Continuous F := continuous_pi fun j => he _
  let B := {p | (∃ f ∈ T, dist (F p) f ≤ r) ∧ ∀ f ∈ T, r ≤ dist (F p) f}
  have hb : IsClosed B := by
    exact (closed_some T (fun _ _ => isClosed_le (hf.dist continuous_const) continuous_const)).inter
      (closed_all fun _ => closed_all fun _ => isClosed_le continuous_const (hf.dist continuous_const))
  have edge : ∀ p ∈ K, (∀ i, p ∈ t i) → p ∈ Bᶜ := by
    intro p hk' ht h
    have hg' : p ∈ G := ⟨hk',mem_iInter.mpr ht⟩
    by_cases cp : C p
    · obtain ⟨f,hf',hlt⟩ := hi p (Or.inr ⟨hg',cp⟩)
      exact hlt.not_ge (h.2 f hf')
    · obtain ⟨f,hf',hle⟩ := h.1
      exact (ho p (Or.inr ⟨hg',cp⟩) f hf').not_ge hle
  obtain ⟨i,h⟩ := (force_open hk hc ha hb.isOpen_compl edge).exists
  obtain ⟨p,hp',ht,hb'⟩ := hit s T r (hi _ (mem_insert _ _)) (ho _ (mem_insert _ _)) i
  exact h p hp' ht hb'

-- One member of the finite list of linear changes works on every sample.
lemma choose_fixed {I Q : Type} (i : I) (S : Finset Q) (P : Q → I → I → I → Prop)
    (h : ∀ t : Finset I, i ∈ t → ∃ q ∈ S, ∀ x ∈ t, ∀ y ∈ t, ∀ j ∈ t, P q x y j) :
    ∃ q ∈ S, ∀ x y j, P q x y j := by
  classical
  have hf : ∃ᶠ t : Finset I in atTop, ∃ q : S, ∀ x ∈ t, ∀ y ∈ t, ∀ j ∈ t, P q x y j := by
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with t ht
    obtain ⟨q,hq,h'⟩ := h t (ht (by simp))
    exact ⟨⟨q,hq⟩,h'⟩
  obtain ⟨q,hq⟩ := frequently_exists.mp hf
  refine ⟨q,q.property,fun x y j => ?_⟩
  obtain ⟨t,ht,hs⟩ := (hq.and_eventually (eventually_ge_atTop ({x,y,j} : Finset I))).exists
  exact ht x (hs (by simp)) y (hs (by simp)) j (hs (by simp))

lemma realize {R : Atlas X} {D : X → Set X} {c : X → ℝ} {m : X → X → ℝ}
    {S : X → Finset (V ≃L[ℝ] V)}
    (hd : ∀ i, IsOpen (D i) ∧ i ∈ D i ∧ D i ⊆ (R i).source)
    (p : X → X → V) (L : X → X → X → V →L[ℂ] V)
    (ht : ∀ t : Finset X, ∀ i ∈ t, ∃ Q ∈ S i, ∀ x ∈ t, x ∈ D i → ∀ y ∈ t, y ∈ D i →
          let a := p i x
          let b := p i y
          dist a b ≤ c i * dist (R i x) (R i y) ∧
          ‖Q (b-a) - (R i y - R i x)‖ ≤ 2⁻¹ * dist (R i y) (R i x) ∧
          ∀ j ∈ t, x ∈ D j → y ∈ D j →
            ‖p j y - p j x - L i j x (b-a)‖ ≤ m i j * dist b a ^ 2) :
    ∃ B : Atlas X, ComplexStructure B ∧ (∀ i, (B i).source = D i) ∧
      (∀ i x, x ∈ D i → p i x = B i x) ∧
      (∀ i x, x ∈ D i → ∀ y, y ∈ D i → dist (p i x) (p i y) ≤ c i * dist (R i x) (R i y)) := by
  have hall (i : X) : ∃ Q ∈ S i, ∀ x y j, x ∈ D i → y ∈ D i →
      dist (p i x) (p i y) ≤ c i * dist (R i x) (R i y) ∧
      ‖Q (p i y - p i x) - (R i y - R i x)‖ ≤ 2⁻¹ * dist (R i y) (R i x) ∧
      (x ∈ D j → y ∈ D j →
        ‖p j y - p j x - L i j x (p i y - p i x)‖ ≤ m i j * dist (p i y) (p i x) ^ 2) := by
    refine choose_fixed i (S i) _ ?_
    intro t hi
    obtain ⟨Q,hQ,h⟩ := ht t i hi
    refine ⟨Q,hQ,?_⟩
    intro x hx y hy j hj h1 h2
    obtain ⟨a,b,d⟩ := h x hx h1 y hy h2
    exact ⟨a,b,d j hj⟩
  choose Q _ hQ using hall
  have ex (i : X) := recover_chart (R i) (hd i).1 (hd i).2.2 (p i) (Q i)
    (fun x hx y hy => (hQ i x y i hx hy).2.1)
  choose B hB hb using ex
  refine ⟨B,⟨fun i => (hB i).symm ▸ (hd i).2.1, ?_⟩,hB,
    fun i x hx => (hb i x hx).symm, fun i x hx y hy => (hQ i x y i hx hy).1⟩
  intro i j x hx hj
  apply from_quadratic (L := L i j x) (M := m i j)
  have hs := (B i).map_source hx
  have hc := (B i).continuousAt_symm hs
  have hn : (B i).symm (B i x) ∈ (B j).source := by rwa [(B i).left_inv hx]
  filter_upwards [(B i).open_target.mem_nhds hs, hc.preimage_mem_nhds
    ((B j).open_source.mem_nhds hn)] with z hz hy
  have hyi := (B i).map_target hz
  rw [(B i).left_inv hx]
  have her : p i ((B i).symm z) = z :=
    (hb i _ (by rwa [← hB])).symm.trans ((B i).right_inv hz)
  rw [hB] at hx hj hyi
  change (B i).symm z ∈ (B j).source at hy
  rw [hB] at hy
  have h := (hQ i x _ j hx hyi).2.2 hj hy
  rw [her] at h
  rw [hb _ _ hy,hb _ _ hj,hb _ _ hx]
  exact h

lemma anchored {A B : Atlas X} (ha : ComplexStructure A) (hb : ComplexStructure B)
    {D : X → Set X} (he : ∀ i, (B i).source = D i)
    (e : X ≃ₜ X) (hm : ∀ i, MapsTo e (D i) (A (e i)).source)
    (hx : ∀ i x, x ∈ D i → B i x = A (e i) (e x)) : Relation.EqvGen Direct A B :=
  restrict_equiv ha hb e (fun i => by rw [he]; exact hm i)
    (fun i x h => hx i x (by rwa [← he]))

lemma same_data {A B : Atlas X} (ha : ComplexStructure A) (hb : ComplexStructure B)
    {D : X → Set X} (he : ∀ i, (A i).source = D i) (he' : ∀ i, (B i).source = D i)
    (hx : ∀ i x, x ∈ D i → A i x = B i x) : Relation.EqvGen Direct A B := by
  apply anchored ha hb he' (Homeomorph.refl X)
  · intro i x h
    show x ∈ (A i).source
    rwa [he]
  · exact fun i x h => (hx i x h).symm

lemma germ_equiv {A P : Atlas X} (ha : ComplexStructure A) (hp : ComplexStructure P)
    (e : X ≃ₜ X) (D : X → Set X) (hd : ∀ i, IsOpen (D i) ∧ i ∈ D i ∧
      D i ⊆ (A i).source ∧ MapsTo e (D i) (P (e i)).source)
    (eq : ∀ i x, x ∈ D i → A i x = P (e i) (e x)) : Relation.EqvGen Direct A P := by
  have hsub (i) : D i ⊆ (A i).source := (hd i).2.2.1
  have ex (i) : ∃ g : OpenPartialHomeomorph X V,
      g.source = D i ∧ ∀ x ∈ D i, g x = A i x := by
    exact ⟨(A i).restrOpen (D i) (hd i).1, inter_eq_self_of_subset_right (hsub i),
      fun _ _ => rfl⟩
  choose R hs hx using ex
  have hR : ComplexStructure R := by
    refine ⟨fun i => (hs i).symm ▸ (hd i).2.1,?_⟩
    intro i j x hi hj
    rw [hs] at hi hj
    rw [hx _ _ hi]
    apply (ha.2 i j x (hsub i hi) (hsub j hj)).congr_of_eventuallyEq
    have ht' := (A i).map_source (hsub i hi)
    have hc := (A i).continuousAt_symm ht'
    filter_upwards [(A i).open_target.mem_nhds ht',
      hc.preimage_mem_nhds ((hd i).1.mem_nhds (by rwa [(A i).left_inv (hsub i hi)])),
      hc.preimage_mem_nhds ((hd j).1.mem_nhds (by rwa [(A i).left_inv (hsub i hi)]))]
      with y hy hi' hj'
    have hi'' : (A i).symm y ∈ D i := hi'
    have hinv := (R i).left_inv (show (A i).symm y ∈ (R i).source by rwa [hs])
    rw [hx _ _ hi'',(A i).right_inv hy] at hinv
    rw [hinv]
    exact hx _ _ hj'
  have hAR := anchored ha hR hs (Homeomorph.refl X) hsub hx
  have hPR := anchored hp hR hs e (fun i => (hd i).2.2.2) (fun i x h =>
    (hx i x h).trans (eq i x h))
  exact .trans _ _ _ hAR (.symm _ _ hPR)

lemma class_constant [T2Space X] [CompactSpace X] (stability : H1) (A : Atlas X)
    (D : X → Set X) (c : X → ℝ) (hsub : ∀ i, D i ⊆ (A i).source)
    (G : Set ((X → X → V) × (X → X → X → V →L[ℂ] V)))
    (realized : ∀ z ∈ G, ∃ B : Atlas X, ComplexStructure B ∧ (∀ i, (B i).source = D i) ∧
      (∀ i x, x ∈ D i → z.1 i x = B i x) ∧
      ∀ i x, x ∈ D i → ∀ y, y ∈ D i → dist (z.1 i x) (z.1 i y) ≤ c i * dist (A i x) (A i y)) :
    let C := fun z : ((X → X → V) × (X → X → X → V →L[ℂ] V)) => ∃ B : Atlas X, ComplexStructure B ∧
      (∀ i, (B i).source = D i) ∧ (∀ i x, x ∈ D i → z.1 i x = B i x) ∧
      Relation.EqvGen Direct A B
    ∀ z ∈ G, ∀ᶠ w in 𝓝 z, w ∈ G → (C w ↔ C z) := by
  intro C z hz
  have iff_class (w : ((X → X → V) × (X → X → X → V →L[ℂ] V))) {B : Atlas X} (hb : ComplexStructure B)
      (hs : ∀ i, (B i).source = D i) (he : ∀ i x, x ∈ D i → w.1 i x = B i x) :
      C w ↔ Relation.EqvGen Direct A B := by
    refine ⟨?_, fun h => ⟨B,hb,hs,he,h⟩⟩
    rintro ⟨B',hb',hs',he',h⟩
    exact .trans _ _ _ h (same_data hb' hb hs' hs fun i x hx =>
      (he' i x hx).symm.trans (he i x hx))
  obtain ⟨B,hb,hs,he,_⟩ := realized z hz
  have ht := stability X B A c hb (fun i => by rw [hs]; exact hsub i) z.1
    (fun i x hx => he i x (by rwa [← hs]))
  have hf : Tendsto Prod.fst (𝓝 z) (𝓝 z.1) := continuous_fst.continuousAt
  filter_upwards [hf.eventually ht] with w hw hw'
  obtain ⟨B',hb',hs',he',hl⟩ := realized w hw'
  have h := hw B' hb' (fun i => (hs' i).trans (hs i).symm)
    (fun i x hx => he' i x (by rwa [← hs'])) (fun i x hx y hy =>
      hl i x (by rwa [← hs']) y (by rwa [← hs']))
  rw [iff_class _ hb' hs' he',iff_class _ hb hs he]
  exact ⟨fun r => .trans _ _ _ r (.symm _ _ h),fun r => .trans _ _ _ r h⟩

lemma bounded_compact {Z : Type} (c : Z → ℝ) (m : Z → Z → ℝ) :
    IsCompact {z : ((Z → Z → V) × (Z → Z → Z → V →L[ℂ] V)) |
      ∀ i x, ‖z.1 i x‖ ≤ c i ∧ ∀ j, ‖z.2 i j x‖ ≤ m i j} := by
  let K₁ := univ.pi fun i : Z => univ.pi fun _ : Z => Metric.closedBall (0 : V) (c i)
  let K₂ := univ.pi fun i : Z => univ.pi fun j : Z => univ.pi fun _ : Z =>
    Metric.closedBall (0 : V →L[ℂ] V) (m i j)
  have h₁ : IsCompact K₁ := isCompact_univ_pi fun i =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have h₂ : IsCompact K₂ := isCompact_univ_pi fun i =>
    isCompact_univ_pi fun j => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hh : {z : ((Z → Z → V) × (Z → Z → Z → V →L[ℂ] V)) | ∀ i x, ‖z.1 i x‖ ≤ c i ∧
      ∀ j, ‖z.2 i j x‖ ≤ m i j} = K₁ ×ˢ K₂ := by
    ext z
    simp only [K₁,K₂,mem_ofPred_eq,mem_prod,Set.mem_pi,mem_univ,forall_const,
      Metric.mem_closedBall,dist_zero_right]
    exact ⟨fun h => ⟨fun i x => (h i x).1,fun i j x => (h i x).2 j⟩,
      fun h i x => ⟨h.1 i x,fun j => h.2 i j x⟩⟩
  rw [hh]
  exact h₁.prod h₂

-- Project a compact set to its error parameter and pass to error zero.
lemma zero_slice {Y : Type} [TopologicalSpace Y] {K : Set Y} (hk : IsCompact K)
    (P : ℝ → Y → Prop) (hc : IsClosed {w : ℝ × Y | P w.1 w.2})
    (h : ∀ r : ℝ, 0 < r → ∃ p ∈ K, P r p) : ∃ p ∈ K, P 0 p := by
  have hh := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hk).inter_right hc).image
    continuous_fst
  have hz : (0 : ℝ) ∈ Prod.fst '' ((Icc (0:ℝ) 1 ×ˢ K) ∩ {w : ℝ × Y | P w.1 w.2}) := by
    apply hh.isClosed.mem_of_tendsto (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show (0 : ℝ) < 1 by norm_num))] with r hr h1
    obtain ⟨p,hp,hh'⟩ := h r hr
    exact ⟨(r,p),⟨⟨⟨le_of_lt hr,le_of_lt h1⟩,hp⟩,hh'⟩,rfl⟩
  obtain ⟨⟨r,p⟩,⟨⟨_,hp⟩,h'⟩,he⟩ := hz
  change r = 0 at he
  subst r
  exact ⟨p,hp,h'⟩

lemma relaxed_closed (R : Atlas X) (D : X → Set X) (c : X → ℝ) (m : X → X → ℝ)
    (S : X → Finset (V ≃L[ℝ] V)) (t : Finset X) :
    IsClosed {z : ℝ × ((X → X → V) × (X → X → X → V →L[ℂ] V)) | ∀ i ∈ t, ∃ Q ∈ S i, ∀ x ∈ t, x ∈ D i → ∀ y ∈ t, y ∈ D i →
          let a := z.2.1 i x
          let b := z.2.1 i y
          dist a b ≤ c i * dist (R i x) (R i y) + z.1 ∧
          ‖Q (b-a) - (R i y - R i x)‖ ≤ 2⁻¹ * dist (R i y) (R i x) + z.1 ∧
          ∀ j ∈ t, x ∈ D j → y ∈ D j →
            ‖z.2.1 j y - z.2.1 j x - z.2.2 i j x (b-a)‖ ≤ m i j * dist b a ^ 2 + z.1} := by
  have hf (i x : X) : Continuous (fun z : ℝ × ((X → X → V) × (X → X → X → V →L[ℂ] V)) => z.2.1 i x) :=
    (continuous_apply x).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have hl (i j x : X) : Continuous (fun z : ℝ × ((X → X → V) × (X → X → X → V →L[ℂ] V)) => z.2.2 i j x) :=
    (continuous_apply x).comp ((continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
  refine closed_all fun i => closed_all fun _ => closed_some (S i) fun Q _ =>
    closed_all fun x => closed_all fun _ => closed_all fun _ =>
    closed_all fun y => closed_all fun _ => closed_all fun _ => ?_
  have ha := hf i x
  have hb := hf i y
  refine (isClosed_le (ha.dist hb) (continuous_const.add continuous_fst)).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_le (((Q.continuous.comp (hb.sub ha)).sub continuous_const).norm) (continuous_const.add continuous_fst)
  · refine closed_all fun j => closed_all fun _ => closed_all fun _ => closed_all fun _ => ?_
    exact isClosed_le (((hf j y).sub (hf j x)).sub ((hl i j x).clm_apply (hb.sub ha))).norm
      ((continuous_const.mul ((hb.dist ha).pow 2)).add continuous_fst)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_179573.main := by
  intro h₁ h₂ B F _ _ _ _ _ _ u v hu hv U T A ht ha
  obtain ⟨P,hp⟩ := product_atlas hv (fun i => (ht.1 i).1) ha.2.1
  refine ⟨P,hp,?_⟩
  obtain ⟨e,D,c,m,S,hd,hpos,hcut⟩ := h₂ B F u v hu hv U T A P ht ha hp
  classical
  let X := B × F
  let Y := ((X → X → V) × (X → X → X → V →L[ℂ] V))
  let J := {ix : X × X // ix.2 ∈ D ix.1}
  let E : J → Y → V := fun j z => z.1 j.val.1 j.val.2
  let a : Y := (fun i x => A i x,0)
  let b : Y := (fun i x => P (e i) (e x),0)
  let K : Set Y := {z | ∀ i x, ‖z.1 i x‖ ≤ c i ∧ ∀ j, ‖z.2 i j x‖ ≤ m i j}
  let tests : Finset X → Set Y := fun t => {z | ∀ i ∈ t, ∃ Q ∈ S i, ∀ x ∈ t, x ∈ D i → ∀ y ∈ t, y ∈ D i →
          let a := z.1 i x
          let b := z.1 i y
          dist a b ≤ c i * dist (A i x) (A i y) ∧
          ‖Q (b-a) - (A i y - A i x)‖ ≤ 2⁻¹ * dist (A i y) (A i x) ∧
          ∀ j ∈ t, x ∈ D j → y ∈ D j →
            ‖z.1 j y - z.1 j x - z.2 i j x (b-a)‖ ≤ m i j * dist b a ^ 2}
  have mono : Antitone tests := by
    intro s t hst z h i hi
    obtain ⟨Q,hQ,h⟩ := h i (hst hi)
    refine ⟨Q,hQ,fun x hx h1 y hy h2 => ?_⟩
    obtain ⟨hl,hr,hj⟩ := h x (hst hx) h1 y (hst hy) h2
    exact ⟨hl,hr,fun j h => hj j (hst h)⟩
  let G := K ∩ ⋂ t, tests t
  let C := fun z : Y => ∃ R : Atlas X, ComplexStructure R ∧
      (∀ i, (R i).source = D i) ∧ (∀ i x, x ∈ D i → z.1 i x = R i x) ∧
      Relation.EqvGen Direct A R
  have hr (z : Y) (hz : z ∈ G) := realize (R := A) (D := D) (c := c) (m := m) (S := S)
    (fun i => ⟨(hd i).1,(hd i).2.1,(hd i).2.2.1⟩) z.1 z.2 (mem_iInter.mp hz.2)
  have hsub (i) : D i ⊆ (A i).source := (hd i).2.2.1
  have hloc := class_constant h₁ A D c hsub G hr
  have he (j) : Continuous (E j) :=
    (continuous_apply j.val.2).comp ((continuous_apply j.val.1).comp continuous_fst)
  let checkAt := fun (t : Finset X) (ε : ℝ) (z : Y) => ∀ i ∈ t, ∃ Q ∈ S i, ∀ x ∈ t, x ∈ D i → ∀ y ∈ t, y ∈ D i →
          let a := z.1 i x
          let b := z.1 i y
          dist a b ≤ c i * dist (A i x) (A i y) + ε ∧
          ‖Q (b-a) - (A i y - A i x)‖ ≤ 2⁻¹ * dist (A i y) (A i x) + ε ∧
          ∀ j ∈ t, x ∈ D j → y ∈ D j →
            ‖z.1 j y - z.1 j x - z.2 i j x (b-a)‖ ≤ m i j * dist b a ^ 2 + ε
  have htc (t : Finset X) : IsClosed (tests t) := by
    have hh : IsClosed {z : Y | checkAt t 0 z} :=
      (relaxed_closed A D c m S t).preimage
        (show Continuous (fun z : Y => ((0 : ℝ),z)) from continuous_const.prodMk continuous_id)
    simp only [checkAt,add_zero] at hh
    exact hh
  by_contra hne
  refine no_barrier (K := K) (t := tests) (bounded_compact c m)
    htc mono E he a b ?_ C hloc ?_
  · intro s T' r h0 h1 t
    let F' := fun z : Y => fun j : s => E j z
    let H := fun (ε : ℝ) (z : Y) => checkAt t ε z ∧
      (∃ f ∈ T', dist (F' z) f ≤ r + ε) ∧
      (∀ f ∈ T', r ≤ dist (F' z) f + ε)
    have hc : IsClosed {w : ℝ × Y | H w.1 w.2} := by
      have hf : Continuous (fun w : ℝ × Y => F' w.2) :=
        (show Continuous F' from continuous_pi fun j => he j).comp continuous_snd
      refine (relaxed_closed A D c m S t).inter (IsClosed.inter ?_ ?_)
      · exact closed_some T' (fun _ _ => isClosed_le (hf.dist continuous_const)
          (continuous_const.add continuous_fst))
      · exact closed_all fun _ => closed_all fun _ => isClosed_le continuous_const
          ((hf.dist continuous_const).add continuous_fst)
    suffices h : ∀ ε : ℝ, 0 < ε → ∃ z ∈ K, H ε z by
      obtain ⟨z,hz,hh⟩ := zero_slice (K := K) (bounded_compact c m) H hc h
      simp only [H,checkAt,add_zero] at hh
      exact ⟨z,hz,hh⟩
    intro ε hε
    let l := fun j : J => j.val.1
    let d := fun j : J => j.val.2
    let u' := t ∪ (s.image l ∪ s.image d)
    have htu : t ⊆ u' := Finset.subset_union_left
    have hs' (j : s) : j.val.val.1 ∈ u' ∧ j.val.val.2 ∈ u' :=
      ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem l j.property)),
       Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d j.property))⟩
    obtain ⟨p,L,hf,hg,hb,hs⟩ := hcut s T' r h0 h1 u' hs' ε hε
    let z : Y := (fun i x => if i ∈ u' ∧ x ∈ u' then p i x else 0,
      fun i j x => if i ∈ u' ∧ x ∈ u' ∧ j ∈ u' then L i j x else 0)
    have hF : F' z = fun i : s => p i.val.val.1 i.val.val.2 := by
      funext i
      exact if_pos (hs' i)
    refine ⟨z,?_,?_,?_,?_⟩
    · intro i x
      constructor
      · dsimp only [z]
        split
        · next h => exact (hb i h.1 x h.2).1.le
        · rw [norm_zero]; exact (hpos i).1.le
      · intro j
        dsimp only [z]
        split
        · next h => exact ((hb i h.1 x h.2.1).2 j h.2.2).le
        · rw [norm_zero]; exact ((hpos i).2 j).le
    · intro i hi
      obtain ⟨Q,hQ,h⟩ := hs i (htu hi)
      refine ⟨Q,hQ,?_⟩
      intro x hx h1' y hy h2'
      obtain ⟨ha',hb',hj⟩ := h x (htu hx) h1' y (htu hy) h2'
      simp only [z,htu hi,htu hx,htu hy,true_and,ite_true]
      refine ⟨ha'.le,hb'.le,?_⟩
      intro j h' hx' hy'
      simpa only [htu h',true_and,ite_true] using (hj j (htu h') hx' hy').le
    · obtain ⟨f,hf',h⟩ := hf
      exact ⟨f,hf',by rw [hF]; exact h.le⟩
    · intro f h
      rw [hF]
      exact (hg f h).le
  · intro z hz w hw heq
    have eq (i x) (h : x ∈ D i) : z.1 i x = w.1 i x := heq ⟨(i,x),h⟩
    have hw' : w = b ∨ (w ∈ G ∧ ¬ C w) := hw
    have hz' : z = a ∨ (z ∈ G ∧ C z) := hz
    rcases hw' with rfl | ⟨hwg,hwn⟩
    · rcases hz' with rfl | ⟨_,R,hR,hs,hx,hAR⟩
      · exact hne (germ_equiv ha.1 hp.1 e D hd eq)
      · have hPR := anchored hp.1 hR hs e (fun i => (hd i).2.2.2) (fun i x h =>
          (hx i x h).symm.trans (eq i x h))
        exact hne (.trans _ _ _ hAR (.symm _ _ hPR))
    · obtain ⟨R,hR,hs,hx,_⟩ := hr w hwg
      apply hwn
      refine ⟨R,hR,hs,hx,?_⟩
      rcases hz' with rfl | ⟨_,R',hR',hs',hx',hAR'⟩
      · exact anchored ha.1 hR hs (Homeomorph.refl X) hsub
          (fun i x h => (hx i x h).symm.trans (eq i x h).symm)
      · exact .trans _ _ _ hAR' (same_data hR' hR hs' hs fun i x h =>
          (hx' i x h).symm.trans ((eq i x h).trans (hx i x h)))

end OMA.R_mo_179573_R2
