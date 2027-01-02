import OMAReductions.R_oeis_a290653_R2

/-!
# The common orientation frame of an equilateral dissection

A nonvertex contact yields a common edge direction by convex separation.
Two equilateral frames sharing one direction are signed dilates up to
translation. A segment avoiding all vertices joins any two tiles, so the
relation propagates from a tile meeting the outer boundary.

Credit: @csjune
-/

section
open Set MeasureTheory OMA.S_oeis_a290653 OMA.R_oeis_a290653_R2

theorem tri_facts {s : ℝ} {T : Set Plane} (h : IsEquilateralTriangle s T) :
    IsCompact T ∧ Convex ℝ T ∧ (interior T).Nonempty := by
  obtain ⟨s0,p,q,r,pq,qr,rp,rfl⟩ := h
  refine ⟨(toFinite _).isCompact_convexHull ℝ,convex_convexHull _ _,
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr ?_⟩
  have hi : AffineIndependent ℝ ![r,q,p] := affineIndependent_iff_not_collinear_set.mpr fun col => by
    rcases col.wbtw_or_wbtw_or_wbtw with w|w|w <;>
      linarith [w.dist_add_dist,dist_comm p q,dist_comm q r,dist_comm r p]
  simpa using hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)

/-- `B` is a translate of a nonzero signed dilate of `A`. -/
def SignedDilate (A B : Set Plane) : Prop :=
  ∃ k : ℝ, k ≠ 0 ∧ ∃ v : Plane, B = (fun x => k • x+v) '' A

theorem SignedDilate.trans {A B C : Set Plane} (h : SignedDilate A B) (g : SignedDilate B C) :
    SignedDilate A C := by
  obtain ⟨k,hk,v,rfl⟩ := h
  obtain ⟨l,hl,w,rfl⟩ := g
  exact ⟨l*k,mul_ne_zero hl hk,l • v+w,by simp [image_image,smul_add,smul_smul,add_assoc]⟩

/-- `A` is an equilateral triangle of side `s` with a side on a level line of `f`. -/
def EdgeIn (f : StrongDual ℝ Plane) (s : ℝ) (A : Set Plane) : Prop :=
  ∃ a b c : Plane, f a = f b ∧ dist a b = s ∧ dist b c = s ∧ dist c a = s ∧ A = convexHull ℝ {a,b,c}

/-- A supporting line through a nonvertex point of a triangle contains one of its sides. -/
theorem exposed_edge {s : ℝ} {p q r z : Plane} {A : Set Plane} (pq : dist p q = s) (qr : dist q r = s)
    (rp : dist r p = s) (hA : A = convexHull ℝ {p,q,r}) (hz : z ∈ A) (nv : z ∉ ({p,q,r} : Set Plane))
    (f : StrongDual ℝ Plane) (bound : ∀ x ∈ A, f x ≤ f z) : EdgeIn f s A := by
  subst hA
  have key : f p = f q ∨ f q = f r ∨ f r = f p := by
    by_contra h
    have inj : InjOn f {p,q,r} := by rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl) e <;> grind
    obtain ⟨ι,_,w,y,w0,w1,yA,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := .univ) fun i _ =>
      mul_nonneg (w0 i) (sub_nonneg.mpr (bound _ (subset_convexHull ℝ _ (yA i))))).mp
      (by simp [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,w1])
    have E i (h : w i ≠ 0) : f (y i) = f (∑ j, w j • y j) :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (h0 i (Finset.mem_univ i))).resolve_left h)).symm
    obtain ⟨j,-,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (w1.trans_ne one_ne_zero)
    have e i : w i • y i = w i • y j := by
      by_cases h : w i = 0
      · simp [h]
      · rw [inj (yA i) (yA j) ((E i h).trans (E j hj).symm)]
    refine nv ?_
    rw [Finset.sum_congr rfl fun i _ => e i,← Finset.sum_smul,w1,one_smul]
    exact yA j
  rcases key with h|h|h
  exacts [⟨p,q,r,h,pq,qr,rp,rfl⟩,⟨q,r,p,h,qr,rp,pq,by rw [pair_comm r p,insert_comm]⟩,
    ⟨r,p,q,h,rp,pq,qr,by rw [insert_comm r p,pair_comm r q]⟩]

/-- Two triangles with parallel sides are signed dilates of each other. -/
theorem dil_of_edges {f : StrongDual ℝ Plane} (hf : f ≠ 0) {s u : ℝ} (s0 : 0 < s) (u0 : 0 < u)
    {A B : Set Plane} (hA : EdgeIn f s A) (hB : EdgeIn f u B) : SignedDilate A B := by
  obtain ⟨a,b,c,fab,ab,bc,ca,rfl⟩ := hA
  obtain ⟨d,e,t,fde,de,et,td,rfl⟩ := hB
  have hab : a ≠ b := dist_pos.mp (ab ▸ s0)
  have hde : d ≠ e := dist_pos.mp (de ▸ u0)
  have span : ℝ ∙ (b-a) = f.toLinearMap.ker := Submodule.eq_of_le_of_finrank_eq (by simp [fab]) (by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := f.toLinearMap)
      fun h => hf (ContinuousLinearMap.coe_inj.mp h)
    rw [finrank_span_singleton (sub_ne_zero.mpr hab.symm)]
    simp at this
    omega)
  obtain ⟨k,par⟩ := Submodule.mem_span_singleton.mp (span ▸ show e-d ∈ f.toLinearMap.ker by simp [fde])
  have hk : k ≠ 0 := fun h => hde (sub_eq_zero.mp (by simpa [h] using par.symm)).symm
  obtain ⟨v,fa⟩ : ∃ v, k • a+v = d := ⟨_,add_sub_cancel _ _⟩
  have fb : k • b+v = e := by linear_combination (norm := module) par+fa
  obtain ⟨w,fc⟩ : ∃ w, k • c+v = w := ⟨_,rfl⟩
  have D := scaled_distance k v
  have ks : |k| * s = u := by rw [← de,← fa,← fb,D,ab]
  have wd : dist w d = u := by rw [← fc,← fa,D,ca,ks]
  have we : dist w e = u := by rw [← fc,← fb,D,dist_comm c,bc,ks]
  have wd' : dist (d+e-w) d = u := by rw [dist_sub_eq_dist_add_left,dist_add_left,dist_comm,we]
  have we' : dist (d+e-w) e = u := by
    rw [dist_sub_eq_dist_add_left,add_comm e,dist_add_right,dist_comm,wd]
  have ne : w ≠ d+e-w := fun h => by
    have := congrArg norm (show (2:ℝ) • (w-d) = e-d by linear_combination (norm := module) h)
    rw [norm_smul,← dist_eq_norm,← dist_eq_norm,wd,dist_comm,de,Real.norm_two] at this
    linarith
  have F (k : ℝ) (v : Plane) (X) : (fun x => k • x+v) '' convexHull ℝ X = convexHull ℝ ((fun x => k • x+v) '' X) :=
    (k • AffineMap.id ℝ Plane+AffineMap.const ℝ Plane v).image_convexHull X
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hde ne wd wd' td we we' ((dist_comm _ _).trans et) with h|h
  · exact ⟨k,hk,v,by rw [F]; simp only [image_insert_eq,image_singleton,fa,fb,fc,h]⟩
  · refine ⟨-k,neg_ne_zero.mpr hk,d+e-v,?_⟩
    have ga : -k • a+(d+e-v) = e := by linear_combination (norm := module) -fa
    have gb : -k • b+(d+e-v) = d := by linear_combination (norm := module) -fb
    have gc : -k • c+(d+e-v) = t := by rw [h]; linear_combination (norm := module) -fc
    rw [F]
    simp only [image_insert_eq,image_singleton,ga,gb,gc]
    rw [insert_comm]

/-- Some segment between two open sets avoids a given countable set. -/
theorem pick_segment {W U V : Set Plane} (hW : W.Countable) (hU : IsOpen U) (hV : IsOpen V)
    (hu : U.Nonempty) (hv : V.Nonempty) : ∃ x ∈ U, ∃ y ∈ V, ∀ z ∈ segment ℝ x y, z ∉ W := by
  have P {U N : Set Plane} (hU : IsOpen U) (hu : U.Nonempty) (hN : volume N = 0) : ∃ x ∈ U, x ∉ N :=
    not_subset.mp fun h => (hU.measure_pos volume hu).ne' (measure_mono_null h hN)
  obtain ⟨x,hx,xW⟩ := P hU hu (hW.measure_zero volume)
  obtain ⟨y,hy,yW⟩ := P hV hv (N := ⋃ w ∈ W, (line[ℝ,x,w] : Set Plane))
    ((measure_biUnion_null_iff hW).mpr fun w _ =>
      Measure.addHaar_affineSubspace volume _ fun h => by
        have := (collinear_pair ℝ x w).finrank_le_one
        rw [← direction_affineSpan,h,AffineSubspace.direction_top] at this
        simp at this)
  exact ⟨x,hx,y,hy,fun z hz zW => yW (mem_biUnion zW
    ((mem_segment_iff_wbtw.mp hz).right_mem_affineSpan_of_left_ne (ne_of_mem_of_not_mem zW xW).symm))⟩

theorem OMA.solution : OMA.R_oeis_a290653_R2.H1 := by
  intro n L S s T outer tiles cover dis i
  have F k := tri_facts (tiles k)
  obtain ⟨cpt,cS,iS⟩ := tri_facts outer
  choose p q r pq qr rp hull using fun k => (tiles k).2
  obtain ⟨L0,a,b,c,ab,bc,ca,hS⟩ := id outer
  let W : Set Plane := {a,b,c} ∪ ⋃ k, {p k,q k,r k}
  have hW : W.Countable := (toFinite _).countable.union (countable_iUnion fun k => (toFinite _).countable)
  have E k (f : StrongDual ℝ Plane) {z} (zk : z ∈ T k) (zW : z ∉ W) (bound : ∀ x ∈ T k, f x ≤ f z) :=
    exposed_edge (pq k) (qr k) (rp k) (hull k) zk (fun h => zW (Or.inr (mem_iUnion.mpr ⟨k,h⟩))) f bound
  have incl k : T k ⊆ S := cover ▸ subset_iUnion T k
  obtain ⟨k,seed⟩ : ∃ k, SignedDilate S (T k) := by
    obtain ⟨x,hx,y,hy,xy⟩ := pick_segment hW isOpen_interior cpt.isClosed.isOpen_compl iS
      (nonempty_compl.mpr cpt.ne_univ)
    obtain ⟨z,hz,zS,zi⟩ := isPreconnected_closed_iff.mp (convex_segment x y).isPreconnected _ _ cpt.isClosed
      isOpen_interior.isClosed_compl (fun w _ => (em (w ∈ interior S)).imp_left fun h => interior_subset h)
      ⟨x,left_mem_segment ℝ x y,interior_subset hx⟩ ⟨y,right_mem_segment ℝ x y,fun h => hy (interior_subset h)⟩
    have zW := xy z hz
    obtain ⟨f,hf,lo⟩ := geometric_hahn_banach_of_nonempty_interior_point cS zi iS
    obtain ⟨k,hk⟩ := mem_iUnion.mp (cover.symm ▸ zS)
    exact ⟨k,dil_of_edges hf L0 (tiles k).1 (exposed_edge ab bc ca hS zS (fun h => zW (Or.inl h)) f lo)
      (E k f hk zW fun x hx => lo x (incl k hx))⟩
  have all j : SignedDilate S (T j) := by
    by_contra hj
    obtain ⟨x,hx,y,hy,xy⟩ := pick_segment hW isOpen_interior isOpen_interior (F k).2.2 (F j).2.2
    have C (Q : Set (Fin n)) : IsClosed (⋃ k ∈ Q, T k) :=
      Q.toFinite.isClosed_biUnion fun k _ => (F k).1.isClosed
    obtain ⟨z,hz,h1,h2⟩ := isPreconnected_closed_iff.mp (convex_segment x y).isPreconnected _ _
      (C {k | SignedDilate S (T k)}) (C {k | SignedDilate S (T k)}ᶜ)
      (by
        rw [← biUnion_union,union_compl_self,biUnion_univ,cover]
        exact cS.segment_subset (incl k (interior_subset hx)) (incl j (interior_subset hy)))
      ⟨x,left_mem_segment ℝ x y,mem_biUnion seed (interior_subset hx)⟩
      ⟨y,right_mem_segment ℝ x y,mem_biUnion hj (interior_subset hy)⟩
    obtain ⟨a,ha,za⟩ := mem_iUnion₂.mp h1
    obtain ⟨b,hb,zb⟩ := mem_iUnion₂.mp h2
    have zW := xy z hz
    obtain ⟨f,c,hf,lo,up⟩ := geometric_hahn_banach_of_nonempty_interior (F a).2.1 (F b).2.1
      (((dis a b fun e => hb (e ▸ ha)).closure_right isOpen_interior).mono_right (by
        rw [(F b).2.1.closure_interior_eq_closure_of_nonempty_interior (F b).2.2]
        exact subset_closure)) (F a).2.2 ⟨z,zb⟩
    obtain rfl := le_antisymm (lo z za) (up z zb)
    obtain ⟨a',b',c',h,r⟩ := E b (-f) zb zW fun x hx => neg_le_neg (up x hx)
    exact hb (ha.trans (dil_of_edges hf (tiles a).1 (tiles b).1 (E a f za zW lo)
      ⟨a',b',c',neg_injective h,r⟩))
  obtain ⟨k,hk,v,e⟩ := all i
  have len : (s i : ℝ) = |k| * L := by
    rw [← triangle_diameter (tiles i),e,triangle_diameter (scaled_triangle outer hk v)]
  refine ⟨(SignType.sign k : ℤ) * s i,v,by rcases hk.lt_or_gt with h|h <;> simp [h],?_⟩
  simpa [len,← mul_assoc,sign_mul_abs,L0.ne'] using e

end
