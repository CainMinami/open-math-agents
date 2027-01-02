import OMAStatements.S_mo_445547_c2

open Bundle Metric Set Filter Topology Function
open OMA.S_mo_445547_c2

namespace LocalPosition

variable {d n k : ℕ}

/- A finite list of at most n points in n-space spans a proper affine subspace.
Its complement is dense, even for the empty list in dimension zero. -/
private lemma avoidDense (q : Fin k → Coord n) (hk : k ≤ n) :
    Dense (↑(affineSpan ℝ (range q)) : Set (Coord n))ᶜ := by
  apply dense_iff_inter_open.mpr
  intro U ho hu
  by_contra hn
  have hs : U ⊆ affineSpan ℝ (range q) := by
    intro y hy
    by_contra he
    exact hn ⟨y, hy, he⟩
  have ht : affineSpan ℝ (range q) = ⊤ := by
    apply top_unique
    rw [← ho.affineSpan_eq_top hu]
    exact affineSpan_le.mpr hs
  cases k with
  | zero => simp at ht
  | succ l =>
    have h := finrank_vectorSpan_range_add_one_le ℝ q
    rw [← direction_affineSpan, ht, AffineSubspace.direction_top] at h
    simp at h
    omega

private lemma addPoint {q : Fin (k+1) → Coord n}
    (h : AffineIndependent ℝ (fun i : Fin k => q i.succ))
    (hv : q 0 ∉ affineSpan ℝ (range (fun i : Fin k => q i.succ))) :
    AffineIndependent ℝ q := by
  let e : {i : Fin (k+1) // i ≠ 0} ↪ Fin k :=
    ⟨fun i => i.val.pred i.property, fun i j he => Subtype.ext (by
      simpa only [Fin.succ_pred] using congrArg Fin.succ he)⟩
  apply AffineIndependent.affineIndependent_of_notMem_span (i := 0)
  · have he : (fun j : Fin k => q j.succ) ∘ e = (fun i => q i.val) := by
      funext i
      exact congrArg q (Fin.succ_pred i.val i.property)
    exact he ▸ h.comp_embedding e
  · intro hm
    apply hv
    refine affineSpan_mono ℝ ?_ hm
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i.pred hi, congrArg q (Fin.succ_pred i hi)⟩

section Sections
variable {M : Type} [MetricSpace M] {E : M → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace (Coord n) E)] [FiberBundle (Coord n) E]
    [VectorBundle ℝ (Coord n) E]

structure Piece (n : ℕ) {M : Type} [MetricSpace M] (E : M → Type)
    [TopologicalSpace (TotalSpace (Coord n) E)] where
  dom : Set M
  closed : IsClosed dom
  sec : ∀ x, E x
  cont : ∀ x ∈ dom, ContinuousAt (fun y => TotalSpace.mk' (Coord n) y (sec y)) x

variable {I C : Type}

/- Only families of distinct colors need to be in general position. -/
def Good (P : I → Piece n E) (c : I → C) : Prop :=
  ∀ k ≤ n+1, ∀ f : Fin k → I, Injective (c ∘ f) →
    ∀ x, (∀ j, x ∈ (P (f j)).dom) → AffineIndependent ℝ (fun j => (P (f j)).sec x)

def ExtendsFamily (P : I → Piece n E) (c : I → C) (s : ∀ x, E x) (x : M) : Prop :=
  ∀ k : Fin (n+1), ∀ f : Fin k.val → I, Injective (c ∘ f) →
    (∀ j, x ∈ (P (f j)).dom) →
    AffineIndependent ℝ (Fin.cons (s x) (fun j => (P (f j)).sec x) : Fin (k.val+1) → E x)

private lemma extendAt [Finite I] {P : I → Piece n E} {c : I → C}
    (hg : Good P c) (x : M) :
    ∃ Q : Piece n E, x ∈ interior Q.dom ∧ ∀ y ∈ Q.dom, ExtendsFamily P c Q.sec y := by
  classical
  let e := trivializationAt (Coord n) E x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let u (i : I) (y : M) := (e ⟨y, (P i).sec y⟩).2
  let T := Σ k : Fin (n+1), Fin k.val → I
  let A (t : T) := affineSpan ℝ (range (fun j => u (t.2 j) x))
  have hd : Dense (⋂ t : T, (↑(A t) : Set (Coord n))ᶜ) :=
    dense_iInter_of_isOpen (fun t => (A t).closed_of_finiteDimensional.isOpen_compl)
      (fun t => avoidDense _ (Nat.le_of_lt_succ t.1.isLt))
  obtain ⟨v, hv⟩ := hd.nonempty
  let s (y : M) := e.symm y v
  have hn : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet := e.open_baseSet.eventually_mem hx
  have he : ∀ᶠ y in 𝓝 x, ExtendsFamily P c s y := by
    unfold ExtendsFamily
    refine eventually_all.mpr fun l => eventually_all.mpr fun f => ?_
    by_cases hi : Injective (c ∘ f)
    · by_cases hm : ∀ j, x ∈ (P (f j)).dom
      · let q (y : M) : Fin (l.val+1) → Coord n := Fin.cons v (fun j => u (f j) y)
        have hq : AffineIndependent ℝ (q x) := by
          apply addPoint
          · have h := ((e.linearEquivAt ℝ x hx).toAffineEquiv.affineIndependent_iff).mpr
              (hg _ l.isLt.le f hi x hm)
            simp only [q, Fin.cons_succ]
            exact h
          · simp only [q, Fin.cons_zero, Fin.cons_succ]
            exact mem_iInter.mp hv ⟨l, f⟩
        have hc : ContinuousAt q x := by
          apply continuousAt_pi.mpr
          intro j
          cases j using Fin.cases with
          | zero => simp only [q, Fin.cons_zero]; exact continuousAt_const
          | succ j =>
            simp only [q, Fin.cons_succ]
            exact (FiberBundle.continuousAt_section (Coord n) x).mp ((P (f j)).cont x (hm j))
        have ho : ∀ᶠ y in 𝓝 x, AffineIndependent ℝ (q y) :=
          hc.eventually (isOpen_setOfPred_affineIndependent.eventually_mem hq)
        filter_upwards [hn, ho] with y hy hqy
        intro _ _
        apply ((e.linearEquivAt ℝ y hy).toAffineEquiv.affineIndependent_iff).mp
        convert hqy using 1 <;> try rfl
        funext j
        cases j using Fin.cases with
        | zero =>
          simp only [comp_apply, Fin.cons_zero, q]
          exact congrArg Prod.snd (e.apply_mk_symm hy v)
        | succ j => simp only [comp_apply, Fin.cons_succ, q]; rfl
      · push Not at hm
        obtain ⟨j, hj⟩ := hm
        filter_upwards [(P (f j)).closed.isOpen_compl.eventually_mem hj] with y hy
        exact fun _ h => (hy (h j)).elim
    · exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨D, hD, hcl, hsub⟩ := exists_mem_nhds_isClosed_subset (hn.and he)
  have hcont : ∀ y ∈ D, ContinuousAt (fun z => TotalSpace.mk' (Coord n) z (s z)) y := by
    intro y hy
    have hb := (hsub hy).1
    have hc := e.continuousOn_symm.continuousAt
      ((e.open_baseSet.prod isOpen_univ).mem_nhds (show (y,v) ∈ _ from ⟨hb, mem_univ _⟩))
    exact hc.comp (f := fun z : M => (z,v)) (continuousAt_id.prodMk continuousAt_const)
  exact ⟨⟨D, hcl, s, hcont⟩, mem_interior_iff_mem_nhds.mpr hD, fun _ hy => (hsub hy).2⟩

omit [∀ x, TopologicalSpace (E x)] [FiberBundle (Coord n) E] [VectorBundle ℝ (Coord n) E] in
private lemma addColor {J : Type} {P : I → Piece n E} {c : I → C} (hg : Good P c)
    (a : C) (Q : J → Piece n E)
    (hQ : ∀ b y, y ∈ (Q b).dom → ExtendsFamily P c (Q b).sec y) :
    Good (Sum.elim P Q) (Sum.elim c (fun _ => a)) := by
  classical
  intro m hm f hi x hx
  by_cases hr : ∃ j b, f j = Sum.inr b
  · cases m with
    | zero =>
      obtain ⟨j, _⟩ := hr
      exact Fin.elim0 j
    | succ m =>
      obtain ⟨j, b, hj⟩ := hr
      let e := Equiv.swap (0 : Fin (m+1)) j
      let g := f ∘ e
      have h0 : g 0 = Sum.inr b := by simp [g, e, hj]
      have hin : Injective (Sum.elim c (fun _ : J => a) ∘ g) := hi.comp e.injective
      have hgx (i) : x ∈ (Sum.elim P Q (g i)).dom := hx (e i)
      have hl (i : Fin m) : ∃ l, g i.succ = Sum.inl l := by
        cases h : g i.succ with
        | inl l => exact ⟨l, rfl⟩
        | inr r =>
          exact (Fin.succ_ne_zero i (hin (show (Sum.elim c (fun _ : J => a) ∘ g) i.succ =
            (Sum.elim c (fun _ : J => a) ∘ g) 0 by simp [h, h0]))).elim
      choose w hw using hl
      have hwc : Injective (c ∘ w) := by
        intro i j hij
        apply Fin.succ_injective m
        apply hin
        simpa only [comp_apply, hw, Sum.elim_inl] using hij
      have hwx (i) : x ∈ (P (w i)).dom := by simpa [hw] using hgx i.succ
      have hbx : x ∈ (Q b).dom := by simpa [h0] using hgx 0
      have hh := hQ b x hbx ⟨m, hm⟩ w hwc hwx
      apply (affineIndependent_equiv e).mp
      change AffineIndependent ℝ (fun i => (Sum.elim P Q (g i)).sec x)
      convert hh using 1
      funext i
      cases i using Fin.cases <;> simp [h0, hw]
  · have hl (i) : ∃ l, f i = Sum.inl l := by
      cases h : f i with
      | inl l => exact ⟨l,rfl⟩
      | inr r => exact (hr ⟨i,r,h⟩).elim
    choose w hw using hl
    have hwc : Injective (c ∘ w) := by
      intro i j hij
      apply hi
      simpa only [comp_apply, hw, Sum.elim_inl] using hij
    simp only [hw, Sum.elim_inl] at hx ⊢
    exact hg _ hm w hwc x hx

variable [CompactSpace M]

private lemma colored (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace (Coord n) E)]
    [FiberBundle (Coord n) E] [VectorBundle ℝ (Coord n) E] (t : Finset C) :
    ∃ (I : Type) (_ : Finite I) (P : I → Piece n E) (c : I → C), Good P c ∧
      ∀ a ∈ t, ∀ x : M, ∃ i, c i = a ∧ x ∈ interior (P i).dom := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, ?_, by simp⟩
    intro k _ f _ x _
    cases k with
    | zero => exact affineIndependent_of_subsingleton _ _
    | succ k => exact (f 0).elim
  | @insert a t _ ih =>
    obtain ⟨I, hI, P, c, hg, hcov⟩ := ih
    choose Q hQ hgood using extendAt hg
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (Q x).dom)
      (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, hQ x⟩)
    refine ⟨I ⊕ ↥s, inferInstance, Sum.elim P (fun b => Q b.val), Sum.elim c (fun _ => a),
      addColor hg a _ (fun b => hgood b.val), ?_⟩
    intro b hb x
    rcases Finset.mem_insert.mp hb with rfl | h
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
      exact ⟨Sum.inr ⟨y,hy⟩, rfl, hxy⟩
    · obtain ⟨i, hi, hxi⟩ := hcov b h x
      exact ⟨Sum.inl i, hi, hxi⟩

end Sections

/- In the sup norm, balls of radius 3t/4 about the lattice of spacing t
cover by their interiors. Equal parity separates even their closures. -/
abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Parity (d : ℕ) := Fin d → Fin 2

private def parity (z : Lattice d) : Parity d :=
  fun i => ⟨(z i % 2).toNat, by omega⟩

private noncomputable def center (t : ℝ) (z : Lattice d) : Coord d :=
  fun i => (z i : ℝ) * t

private lemma gridCover {t : ℝ} (ht : 0 < t) (u : Coord d) :
    ∃ z : Lattice d, u ∈ ball (center t z) (3*t/4) := by
  refine ⟨fun i => round (u i / t), mem_ball.mpr ((dist_pi_lt_iff (by positivity)).mpr ?_)⟩
  intro i
  rw [Real.dist_eq]
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (u i / t)) (abs_nonneg t)
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ ht.ne', abs_of_pos ht] at h
  exact h.trans_lt (by linarith)

private lemma gridUnique {t : ℝ} (ht : 0 < t) {z w : Lattice d}
    (hc : parity z = parity w) {u : Coord d}
    (hz : u ∈ closedBall (center t z) (3*t/4))
    (hw : u ∈ closedBall (center t w) (3*t/4)) : z = w := by
  funext i
  have hi := congrArg Fin.val (congrFun hc i)
  change (z i % 2).toNat = (w i % 2).toNat at hi
  have hz' := (dist_pi_le_iff (by positivity : 0 ≤ 3*t/4)).mp (mem_closedBall.mp hz) i
  have hw' := (dist_pi_le_iff (by positivity : 0 ≤ 3*t/4)).mp (mem_closedBall.mp hw) i
  simp only [center, Real.dist_eq, abs_le] at hz' hw'
  by_contra hne
  have hh : z i + 2 ≤ w i ∨ w i + 2 ≤ z i := by omega
  rcases hh with h | h
  · have hr : (z i : ℝ) + 2 ≤ w i := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hr ht.le]
  · have hr : (w i : ℝ) + 2 ≤ z i := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hr ht.le]

section Disks
variable {M : Type} [MetricSpace M] [ChartedSpace (Coord d) M]
    {I A : Type} {ε : ℝ}

/- Choose the mesh only after all colors have been prepared. One Lebesgue
number works for all colors on the compact part of a chart. -/
private lemma inChart (a : M) (K : Set M) (hK : IsCompact K)
    (hs : K ⊆ (chartAt (Coord d) a).source) (hε : 0 < ε)
    (U : I → Set M) (ho : ∀ i, IsOpen (U i)) (c : I → A × Parity d)
    (b : A) (hc : ∀ (p : Parity d) (x : M), ∃ i, c i = (b,p) ∧ x ∈ U i) :
    ∃ (J : Type) (D : J → Set M) (f : J → I),
      (∀ j, SmallDisk d ε (D j) ∧ D j ⊆ U (f j) ∧ (c (f j)).1 = b) ∧
      (∀ x ∈ K, ∃ j, x ∈ interior (D j)) ∧
      ∀ j l, c (f j) = c (f l) → ∀ x, x ∈ D j → x ∈ D l → j = l := by
  classical
  let e := chartAt (Coord d) a
  choose g hg hmem using hc
  let V (x : M) := ball x (ε/2) ∩ ⋂ p, U (g p x)
  have hopen (x : M) : IsOpen (V x) :=
    isOpen_ball.inter (isOpen_iInter_of_finite fun _ => ho _)
  have hcov : e '' K ⊆ ⋃ x : M, e.target ∩ e.symm ⁻¹' V x := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_iUnion.mpr ⟨x, e.map_source (hs hx), ?_⟩
    rw [mem_preimage, e.left_inv (hs hx)]
    exact ⟨mem_ball_self (by positivity), mem_iInter.mpr fun p => hmem p x⟩
  have hcomp : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hs)
  obtain ⟨δ,hδ,hsub⟩ := lebesgue_number_lemma_of_metric hcomp
    (fun x => e.symm.isOpen_inter_preimage (hopen x)) hcov
  let t := min δ ε / 2
  have ht : 0 < t := by unfold t; positivity
  have hδt : 2*t ≤ δ := by unfold t; linarith [min_le_left δ ε]
  have het : 3*t/4 < ε := by unfold t; linarith [min_le_right δ ε]
  let B (z : Lattice d) := closedBall (center t z) (3*t/4)
  let J := {z : Lattice d // ∃ u ∈ e '' K, u ∈ ball (center t z) (3*t/4)}
  have hm (j : J) : ∃ x : M, B j.val ⊆ e.target ∩ e.symm ⁻¹' V x := by
    obtain ⟨u, hu, hu'⟩ := j.property
    obtain ⟨x, hx⟩ := hsub u hu
    refine ⟨x, fun v hv => hx (mem_ball.mpr ?_)⟩
    have hv' := mem_closedBall.mp hv
    linarith [dist_triangle_right v u (center t j.val), mem_ball.mp hu']
  choose y hy using hm
  have htarget (j : J) : B j.val ⊆ e.target := fun _ h => (hy j h).1
  let D (j : J) := e.symm '' B j.val
  have hV (j : J) : D j ⊆ V (y j) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hy j hu).2
  refine ⟨J, D, fun j => g (parity j.val) (y j), ?_, ?_, ?_⟩
  · intro j
    refine ⟨⟨?_, ?_, a, center t j.val, 3*t/4, by positivity, het, htarget j, rfl⟩,
      fun x hx => mem_iInter.mp (hV j hx).2 _, congrArg Prod.fst (hg _ _)⟩
    · exact (isCompact_closedBall _ _).image_of_continuousOn
        (e.symm.continuousOn.mono (htarget j))
    · intro x hx z hz
      linarith [mem_ball.mp (hV j hx).1, mem_ball.mp (hV j hz).1, dist_triangle_right x z (y j)]
  · intro x hx
    obtain ⟨z,hz⟩ := gridCover ht (e x)
    let j : J := ⟨z, e x, ⟨x, hx, rfl⟩, hz⟩
    refine ⟨j, interior_maximal (image_mono ball_subset_closedBall)
      (e.symm.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans (htarget j))) ?_⟩
    exact ⟨e x, hz, e.left_inv (hs hx)⟩
  · intro j l h x hx hx'
    have hu (r : J) (hr : x ∈ D r) : e x ∈ B r.val := by
      obtain ⟨v,hv,heq⟩ := hr
      rw [← heq, e.right_inv (htarget r hv)]
      exact hv
    have hp : parity j.val = parity l.val := by simpa only [hg, Prod.mk.injEq, true_and] using h
    exact Subtype.ext (gridUnique ht hp (hu j hx) (hu l hx'))

end Disks

end LocalPosition

open LocalPosition

theorem OMA.solution : type_of% @OMA.S_mo_445547_c2.main := by
  classical
  intro d n M _ _ _ E _ _ _ _ _ _ ε hε
  -- Choose compact portions of finitely many charts before fixing the colors.
  have hloc (x : M) : ∃ K : Set M, x ∈ interior K ∧ IsCompact K ∧ K ⊆ (chartAt (Coord d) x).source := by
    obtain ⟨K,hK,hcl,hs⟩ := exists_mem_nhds_isClosed_subset
      ((chartAt (Coord d) x).open_source.mem_nhds (mem_chart_source _ x))
    exact ⟨K, mem_interior_iff_mem_nhds.mpr hK, hcl.isCompact, hs⟩
  choose K hK hcomp hsource using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, hK x⟩)
  obtain ⟨I, hI, P, c, hg, hcov⟩ := colored (n := n) E (Finset.univ : Finset (↥t × Parity d))
  let U (i : I) := interior (P i).dom
  choose J D f hD hcover huniq using fun a : ↥t =>
    inChart a.val (K a.val) (hcomp a.val) (hsource a.val) hε U
      (fun _ => isOpen_interior) c a (fun p => hcov (a,p) (Finset.mem_univ _))
  let L := Σ a : ↥t, J a
  let disk (l : L) := D l.1 l.2
  let idx (l : L) := f l.1 l.2
  have hsub (l : L) : disk l ⊆ (P (idx l)).dom :=
    (hD l.1 l.2).2.1.trans interior_subset
  have hsep (l r : L) (he : c (idx l) = c (idx r)) (x : M) (hl : x ∈ disk l)
      (hr : x ∈ disk r) : l = r := by
    obtain ⟨a,j⟩ := l
    obtain ⟨b,k⟩ := r
    have hab : a = b := (hD a j).2.2.symm.trans ((congrArg Prod.fst he).trans (hD b k).2.2)
    subst b
    exact congrArg (Sigma.mk a) (huniq a j k he x hl hr)
  have hall : (univ : Set M) ⊆ ⋃ l : L, interior (disk l) := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (ht hx)
    obtain ⟨j,hj⟩ := hcover ⟨a,ha⟩ x (interior_subset hxa)
    exact mem_iUnion.mpr ⟨⟨⟨a,ha⟩,j⟩,hj⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) hall
  refine ⟨↥s, inferInstance, fun i => disk i.val, fun i => (P (idx i.val)).sec,
    fun i => (hD i.val.1 i.val.2).1, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨l,hl⟩, hxl⟩
  · intro i x hx
    exact ((P (idx i.val)).cont x (hsub i.val hx)).continuousWithinAt
  · intro p hp w hw x hx
    refine hg (p+1) (Nat.succ_le_succ hp) (fun j => idx (w j).val) ?_ x
      (fun j => hsub _ (hx j))
    intro j k he
    exact hw (Subtype.ext (hsep _ _ he x (hx j) (hx k)))
