import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H3_R1

-- Credit: @leviathofnoesia
open OMA.S_neural_code_max_closed_dimension_grows

section
/-!
Closed code definitions from Qwert-ly and the cap lemma from PythonProgrammer77.
These excerpts avoid importing the conjecture as an unproved declaration.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/statements/neural-code-max-closed-dimension-grows.lean
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R3.lean
-/
open Set
namespace ClosedGrowth

variable {n : ℕ}

lemma pattern {E : Type} (U : Fin n → Set E) (x : E) :
    ∃ s : Finset (Fin n), ∀ i, x ∈ U i ↔ i ∈ s := by
  classical
  exact ⟨Finset.univ.filter fun i => x ∈ U i, fun i => by simp⟩


lemma polytopeCuts {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]
    (q : I → E) (f : I → E →L[ℝ] ℝ)
    (sep : ∀ i j, i ≠ j → f i (q i) < f i (q j))
    (O : I → Set E) (op : ∀ i, IsOpen (O i)) (mem : ∀ i, q i ∈ O i) :
    ∃ H : I → Set E, (∀ i, IsClosed (H i) ∧ Convex ℝ (H i)) ∧
      (∀ i, q i ∉ H i) ∧
      ∀ z ∈ convexHull ℝ (range q), ∀ i, z ∉ H i →
        z ∈ O i ∧ ∀ j, i ≠ j → z ∈ H j := by
  classical
  let K := convexHull ℝ (range q)
  have kc : IsCompact K := (finite_range q).isCompact_convexHull ℝ
  have inj : Function.Injective q := by
    intro i j h
    by_contra hn
    exact (sep i j hn).ne (congrArg (f i) h)
  obtain ⟨N,hN,dis⟩ := (finite_range q).t2_separation
  have expose (i : I) : K ⊆ {z | z = q i ∨ f i (q i) < f i z} := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      by_cases h : i = j
      · exact Or.inl (congrArg q h.symm)
      · exact Or.inr (sep i j h)
    · apply convex_iff_forall_pos.mpr
      rintro x hx y hy a b ha hb hab
      change _ = q i ∨ f i (q i) < f i (a • x + b • y)
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · left
        rw [← add_smul,hab,one_smul]
      · right
        nlinarith [mul_lt_mul_of_pos_left hy hb,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,mul_lt_mul_of_pos_left hy hb,
          congrArg (fun t => t * f i (q i)) hab]
  have cutoff (i : I) : ∃ r : ℝ, f i (q i) < r ∧
      ∀ z ∈ K, f i z < r → z ∈ O i ∩ N (q i) := by
    let A := K \ (O i ∩ N (q i))
    rcases A.eq_empty_or_nonempty with ha|ha
    · refine ⟨f i (q i) + 1, by linarith, fun z hz _ => ?_⟩
      by_contra bad
      exact (Set.notMem_empty z) (ha ▸ (show z ∈ A from ⟨hz,bad⟩))
    · have compact : IsCompact A := kc.diff ((op i).inter (hN _).2)
      obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn ha (f i).continuous.continuousOn
      have ne : z ≠ q i := fun e => hz.2 (e.symm ▸ (show q i ∈ O i ∩ N (q i)
        from ⟨mem i,(hN _).1⟩))
      refine ⟨f i z, (expose i hz.1).resolve_left ne, fun w hw hw' => ?_⟩
      by_contra bad
      exact hw'.not_ge (hmin (show w ∈ A from ⟨hw,bad⟩))
  choose r hr good using cutoff
  refine ⟨fun i => {z | r i ≤ f i z}, fun i => ⟨isClosed_le continuous_const (f i).continuous,
    convex_halfSpace_ge (f i).toLinearMap.isLinear _⟩, fun i => (hr i).not_ge, ?_⟩
  intro z hz i hi
  have hzi := good i z hz (lt_of_not_ge hi)
  refine ⟨hzi.1,fun j hij => ?_⟩
  by_contra bad
  exact Set.disjoint_left.mp
    (dis (mem_range_self i) (mem_range_self j) (inj.ne hij)) hzi.2
    (good j z hz (lt_of_not_ge bad)).2


end ClosedGrowth
end

section
/-!
The witness restriction and the convex hull argument adapt PythonProgrammer77's
R3 and R1.H1.R2. Here only the neurons used in the additional words cost axes.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R1.H1.R2.lean
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R3.lean
-/
open Set Module
namespace ClosedGrowth
variable {n d r : ℕ}

/-- Restrict all fields to one compact convex body, preserving every word. -/
lemma compactModel {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d) :
    ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d)), Codes C U ∧
      ∀ i, IsCompact (U i) ∧ Convex ℝ (U i) := by
  obtain ⟨U, hc, hu⟩ := h
  choose p hp using fun a : C => (hc a.val).mp a.property
  let B := convexHull ℝ (Set.range p)
  refine ⟨fun i => B ∩ U i, ?_, fun i =>
    ⟨((finite_range p).isCompact_convexHull ℝ).inter_right (hu i).1,
    (convex_convexHull ℝ _).inter (hu i).2⟩⟩
  intro a
  constructor
  · intro ha
    have hb : p ⟨a, ha⟩ ∈ B := subset_convexHull ℝ _ (mem_range_self _)
    exact ⟨p ⟨a, ha⟩, fun i => ⟨fun h => (hp ⟨a, ha⟩ i).mp h.2,
      fun hi => ⟨hb, (hp ⟨a, ha⟩ i).mpr hi⟩⟩⟩
  · rintro ⟨x,hx⟩
    by_cases hb : x ∈ B
    · exact (hc a).mpr ⟨x, fun i => ⟨fun hi => (hx i).mp ⟨hb, hi⟩,
        fun hi => ((hx i).mpr hi).2⟩⟩
    · have : a = ∅ := Finset.ext fun i => by
        simp only [Finset.notMem_empty, iff_false]
        exact fun hi => hb ((hx i).mpr hi).1
      rwa [this]

lemma compactPlus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hc : IsCompact A) (hv : Convex ℝ A) (hb : B.Finite) :
    IsCompact (convexHull ℝ (A ∪ B)) := by
  rcases A.eq_empty_or_nonempty with e|ha
  · rw [e,empty_union]
    exact hb.isCompact_convexHull ℝ
  rcases B.eq_empty_or_nonempty with e|hn
  · rwa [e,union_empty,convexHull_eq_self.mpr hv]
  rw [convexHull_union ha hn,convexHull_eq_self.mpr hv]
  let f (z : E × E × ℝ) := (1 - z.2.2) • z.1 + z.2.2 • z.2.1
  have cont : Continuous f := by unfold f; fun_prop
  have same : convexJoin ℝ A (convexHull ℝ B) =
      f '' (A ×ˢ (convexHull ℝ B ×ˢ Icc (0 : ℝ) 1)) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨x,hx,y,hy,h⟩
      rw [segment_eq_image] at h
      obtain ⟨t,ht,e⟩ := h
      exact ⟨(x,y,t),⟨hx,hy,ht⟩,e⟩
    · rintro ⟨⟨x,y,t⟩,⟨hx,hy,ht⟩,rfl⟩
      exact ⟨x,hx,y,hy,by rw [segment_eq_image]; exact ⟨t,ht,rfl⟩⟩
  rw [same]
  exact (hc.prod ((hb.isCompact_convexHull ℝ).prod isCompact_Icc)).image cont


/-- Give each missing word a linear score maximized precisely on its neurons. -/
theorem scoreFields {C B D : Set (Finset (Fin n))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (live : ∀ a ∈ D, a.Nonempty)
    (free : ∀ a ∈ D, ∀ b ⊆ a, b ∈ C)
    (scoreMap : Fin n → EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (pos : Finset (Fin n) → EuclideanSpace ℝ (Fin r))
    (support : ∀ s ∈ D, ∀ i ∈ s, ∀ j,
      scoreMap j (pos s) ≤ scoreMap i (pos s) ∧
      (scoreMap j (pos s) = scoreMap i (pos s) → j ∈ s)) :
    ∃ (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
      (V : Fin n → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r))),
      Codes B U ∧ (∀ i, IsCompact (U i) ∧ Convex ℝ (U i)) ∧
      (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (∀ x i, (x,0) ∈ V i ↔ x ∈ U i) ∧
      (∀ a ∈ D, ∀ i, (0,pos a) ∈ V i ↔ i ∈ a) ∧
      ∀ z a, (∀ i, z ∈ V i ↔ i ∈ a) → a ∈ C := by
  classical
  obtain ⟨U,hu,geo⟩ := compactModel he h
  let E := EuclideanSpace ℝ (Fin d)
  let G := EuclideanSpace ℝ (Fin r)
  let X := E × G
  let L (i : Fin n) := (scoreMap i).comp (LinearMap.snd ℝ E G)
  let q (s : Finset (Fin n)) : X := (0,pos s)
  have score (s) (sc : s ∈ D) (i) (si : i ∈ s) (j) :
      L j (q s) ≤ L i (q s) ∧ (L j (q s) = L i (q s) → j ∈ s) :=
    support s sc i si j
  let A (i) := U i ×ˢ ({0} : Set G)
  let R (i : Fin n) := q '' {s | s ∈ D ∧ i ∈ s}
  let V (i) := convexHull ℝ (A i ∪ R i)
  have cv (i) : Convex ℝ (A i) := (geo i).2.prod (convex_singleton _)
  have cc (i) : IsCompact (V i) :=
    (compactPlus ((geo i).1.prod isCompact_singleton) (cv i)
      (Set.Finite.image q (Set.toFinite _)))
  have height (i z) (hz : z ∈ A i) (j) : L j z = 0 := by
    change scoreMap j z.2 = 0
    rw [show z.2 = 0 from hz.2,map_zero]
  have control (i) (a : Finset (Fin n)) (bad : a ∉ C) :
      V i ⊆ {z | (∀ j, L j z ≤ L i z) ∧ ((∀ j ∈ a, L j z = L i z) → z ∈ A i)} := by
    apply convexHull_min
    · rintro z (hz|⟨s,⟨sc,si⟩,rfl⟩)
      · exact ⟨fun j => le_of_eq ((height i z hz j).trans (height i z hz i).symm),fun _ => hz⟩
      · refine ⟨fun j => ?_,fun ties => ?_⟩
        · exact (score s sc i si j).1
        · apply False.elim (bad (free s sc a ?_))
          intro j hj
          exact (score s sc i si j).2 (ties j hj)
    · apply convex_iff_forall_pos.mpr
      rintro x ⟨tx,ax⟩ y ⟨ty,ay⟩ u w up wp sum
      have val (j) : L j (u • x + w • y) = u * L j x + w * L j y := by
        rw [map_add,map_smul,map_smul]; rfl
      refine ⟨fun j => ?_,fun ties => ?_⟩
      · rw [val,val]
        exact add_le_add (mul_le_mul_of_nonneg_left (tx j) up.le)
          (mul_le_mul_of_nonneg_left (ty j) wp.le)
      · apply cv i (ax ?_) (ay ?_) up.le wp.le sum
        · intro j hj
          have e := ties j hj
          rw [val,val] at e
          exact le_antisymm (tx j) (le_of_not_gt fun lt =>
            (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt up)
              (mul_le_mul_of_nonneg_left (ty j) wp.le)).ne e)
        · intro j hj
          have e := ties j hj
          rw [val,val] at e
          exact le_antisymm (ty j) (le_of_not_gt fun lt =>
            (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (tx j) up.le)
              (mul_lt_mul_of_pos_left lt wp)).ne e)
  have old (x : E) (i) : (x,(0 : G)) ∈ V i ↔ x ∈ U i := by
    constructor
    · intro hx
      have ties (j) (_ : j ∈ (Finset.univ : Finset (Fin n))) :
          L j (x,0) = L i (x,0) := by change scoreMap j 0 = scoreMap i 0; simp
      exact ((control i _ nf hx).2 ties).1
    · exact fun hx => subset_convexHull ℝ _ (Or.inl ⟨hx,rfl⟩)
  refine ⟨U,V,hu,geo,fun i => ⟨cc i,convex_convexHull ℝ _⟩,old,?_,?_⟩
  · intro a ha i
    obtain ⟨j,hj⟩ := live a ha
    change q a ∈ V i ↔ i ∈ a
    constructor
    · intro hi
      have le := (control i _ nf hi).1 j
      exact (score a ha j hj i).2 (le_antisymm (score a ha j hj i).1 le)
    · exact fun hi => subset_convexHull ℝ _ (Or.inr ⟨a,⟨ha,hi⟩,rfl⟩)
  · intro z a hx
    by_contra bad
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => bad (eq ▸ sub he))
    have ties (j) (hj : j ∈ a) : L j z = L i z :=
      le_antisymm ((control i a bad ((hx i).mpr hi)).1 j)
        ((control j a bad ((hx j).mpr hj)).1 i)
    have z0 : z.2 = 0 := ((control i a bad ((hx i).mpr hi)).2 ties).2
    have eq : (z.1,(0 : G)) = z := Prod.ext rfl z0.symm
    exact bad (sub ((hu a).mpr ⟨z.1,fun j => by rw [← old,eq,hx]⟩))


theorem addByScores {C B : Set (Finset (Fin n))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (free : ∀ a ∈ C, a ∉ B → ∀ b ⊆ a, b ∈ C)
    (scoreMap : Fin n → EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (pos : Finset (Fin n) → EuclideanSpace ℝ (Fin r))
    (support : ∀ s ∈ C, s ∉ B → ∀ i ∈ s, ∀ j,
      scoreMap j (pos s) ≤ scoreMap i (pos s) ∧
      (scoreMap j (pos s) = scoreMap i (pos s) → j ∈ s)) :
    RealizableIn C (d+r) := by
  let D := C \ B
  have live (a) (ha : a ∈ D) : a.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun eq => ha.2 (eq ▸ he))
  obtain ⟨U,V,hu,_,gv,old,add,legal⟩ := scoreFields he nf sub h live
    (fun a ha => free a ha.1 ha.2) scoreMap pos (fun s hs => support s hs.1 hs.2)
  let X := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r)
  let e : EuclideanSpace ℝ (Fin (d+r)) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,finrank_prod])
  refine ⟨fun i => e ⁻¹' V i,?_,fun i =>
    ⟨(gv i).1.isClosed.preimage e.toLinearMap.continuous_of_finiteDimensional,
      (gv i).2.linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    by_cases hb : a ∈ B
    · obtain ⟨x,hx⟩ := (hu a).mp hb
      exact ⟨e.symm (x,0),fun i => by rw [mem_preimage,e.apply_symm_apply,old,hx]⟩
    exact ⟨e.symm (0,pos a),fun i => by rw [mem_preimage,e.apply_symm_apply]; exact add a ⟨ha,hb⟩ i⟩
  · rintro ⟨x,hx⟩
    exact legal (e x) a hx

/-- If all added labels use proper subsets of a fixed group of r+1
neurons, only r extra coordinates are needed, regardless of the others. -/
theorem addSupported {C B : Set (Finset (Fin n))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (free : ∀ a ∈ C, a ∉ B → ∀ b ⊆ a, b ∈ C)
    (e : Fin (r+1) ↪ Fin n)
    (supp : ∀ a ∈ C, a ∉ B → (∀ i ∈ a, i ∈ range e) ∧ ∃ j, e j ∉ a) :
    RealizableIn C (d+r) := by
  classical
  let G := EuclideanSpace ℝ (Fin r)
  let P : Fin (r+1) → G →ₗ[ℝ] ℝ := Fin.cases 0 fun j => (EuclideanSpace.proj j).toLinearMap
  let L (i : Fin n) : G →ₗ[ℝ] ℝ :=
    if i ∈ range e then ∑ j, (P (Function.invFun e i) - P j) else 0
  let v (s : Finset (Fin n)) (j : Fin (r+1)) : ℝ := if e j ∈ s then 1 else 0
  let q (s : Finset (Fin n)) : G :=
    (EuclideanSpace.equiv (Fin r) ℝ).symm fun j => v s j.succ - v s 0
  have base (s j) : P j (q s) = v s j - v s 0 := by
    induction j using Fin.cases with
    | zero => change (0 : ℝ) = _; rw [sub_self]
    | succ j => rfl
  have eval (s j) : L (e j) (q s) = ∑ k, (v s j - v s k) := by
    simp only [L,if_pos (mem_range_self j),Function.leftInverse_invFun e.injective j,
      LinearMap.sum_apply,LinearMap.sub_apply,base,sub_sub_sub_cancel_right]
  apply addByScores he nf sub h free L q
  intro s sc sb i si j
  obtain ⟨inside,k,hk⟩ := supp s sc sb
  obtain ⟨a,rfl⟩ := inside i si
  rw [eval]
  have va : v s a = 1 := if_pos si
  have pos : 0 < ∑ t, (v s a - v s t) := by
    apply Finset.sum_pos' _ ⟨k,Finset.mem_univ _,by simp [va,v,hk]⟩
    intro t _
    rw [va]
    unfold v
    split <;> simp
  by_cases hj : j ∈ range e
  · obtain ⟨b,rfl⟩ := hj
    rw [eval]
    by_cases sm : e b ∈ s
    · rw [show v s b = v s a by simp [v,sm,si]]
      exact ⟨le_rfl,fun _ => sm⟩
    have neg : (∑ t, (v s b - v s t)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro t _
      rw [show v s b = 0 by simp [v,sm]]
      unfold v
      split <;> simp
    exact ⟨neg.trans pos.le,fun eq => ((neg.trans_lt pos).ne eq).elim⟩
  · rw [show L j = 0 from if_neg hj, LinearMap.zero_apply]
    exact ⟨pos.le,fun eq => (pos.ne eq).elim⟩

end ClosedGrowth
end

section
/-! A small radial change lets every face barycenter be exposed by a
different functional for each omitted letter. Its positive side contains
every ray whose label includes that letter. -/
open Set Filter
open scoped RealInnerProductSpace Topology Classical
namespace ClosedGrowth
variable {n r : ℕ}


theorem bend {I : Type} [Finite I] (p : I → (EuclideanSpace ℝ (Fin r))) (inj : Function.Injective p)
    (L : Fin n → (EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ) (c : Fin n) (a : I → Finset (Fin n))
    (pos : ∀ s i, i ∈ a s → 0 < L i (p s))
    (neg : ∀ s i, i ≠ c → i ∉ a s → L i (p s) = -1) :
    ∃ (q : I → (EuclideanSpace ℝ (Fin r))) (f : I → Fin n → (EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ),
      (∀ s, ∃ k : ℝ, 0 < k ∧ q s = k • p s) ∧
      ∀ s i, i ≠ c → i ∉ a s → f s i (q s) = -1 ∧
        (∀ t, s ≠ t → -1 < f s i (q t)) ∧ (∀ t, i ∈ a t → 0 < f s i (p t)) := by
  let F (u : ℝ) (s : I) i := (1 - u * ‖p s‖ ^ 2) • L i - (2*u) • innerSL ℝ (p s)
  have ev : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ s i t, i ∈ a t → 0 < F u s i (p t) := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro t
    by_cases it : i ∈ a t
    · have cont : Continuous (fun u : ℝ =>
          (1-u*‖p s‖^2) * L i (p t) - 2*u*⟪p s,p t⟫) := by fun_prop
      have lt : 0 < (1-(0 : ℝ)*‖p s‖^2) * L i (p t) - 2*0*⟪p s,p t⟫ := by
        simpa using pos t i it
      exact ((cont.continuousAt.continuousWithinAt (s := Set.Ioi 0)).eventually
        (lt_mem_nhds lt)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (it h).elim
  obtain ⟨u,ok,up⟩ := (ev.and self_mem_nhdsWithin).exists
  change 0 < u at up
  let D (s : I) := 1 + u * ‖p s‖ ^ 2
  have dp (s) : 0 < D s := by unfold D; positivity
  let q (s : I) := (D s)⁻¹ • p s
  refine ⟨q,F u,fun s => ⟨_,inv_pos.mpr (dp s),rfl⟩,?_⟩
  intro s i ic si
  have calcF (t : I) (ti : i ∉ a t) :
      F u s i (q t) = -1 + u * ‖p s - p t‖ ^ 2 / D t := by
    unfold q
    rw [map_smul,smul_eq_mul,norm_sub_sq_real]
    change (D t)⁻¹ * ((1 - u * ‖p s‖ ^ 2) * L i (p t) - 2*u*⟪p s,p t⟫) = _
    rw [neg t i ic ti]
    have nz := (dp t).ne'
    field_simp
    unfold D
    ring
  refine ⟨by simp [calcF s si],?_,fun t => ok s i t⟩
  intro t ne
  by_cases it : i ∈ a t
  · unfold q
    rw [map_smul,smul_eq_mul]
    exact lt_trans (by norm_num : (-1 : ℝ) < 0) (mul_pos (inv_pos.mpr (dp t)) (ok s i t it))
  rw [calcF t it]
  exact lt_add_of_pos_right _ (div_pos (mul_pos up
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne))))) (dp t))

/-- Normalized scores on proper nonempty subsets of the letters other than c. -/
theorem faceScores (c : Fin (r+2)) (A : Set (Finset (Fin (r+2))))
    (nonempty : ∀ a ∈ A, a.Nonempty) (avoid : ∀ a ∈ A, c ∉ a)
    (proper : ∀ a ∈ A, ∃ j, j ≠ c ∧ j ∉ a) :
    ∃ (p : A → (EuclideanSpace ℝ (Fin r))) (L : Fin (r+2) → (EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ), Function.Injective p ∧
      (∀ (a : A) i, i ∈ a.val → 0 < L i (p a)) ∧
      (∀ (a : A) i, i ≠ c → i ∉ a.val → L i (p a) = -1) ∧
      (∀ (a : A) i, i ∈ a.val → ∀ j, L j (p a) ≤ L i (p a) ∧
        (L j (p a) = L i (p a) → j ∈ a.val)) := by
  classical
  let e := c.succAboveEmb
  let P : Fin (r+1) → (EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ := Fin.cases 0 fun j => EuclideanSpace.proj j
  let L (i : Fin (r+2)) : (EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ :=
    if i = c then 0 else ∑ j, (P (Function.invFun e i) - P j)
  let v (s : A) (j : Fin (r+1)) : ℝ := if e j ∈ s.val then 1 else 0
  let X (s : A) : (EuclideanSpace ℝ (Fin r)) :=
    (EuclideanSpace.equiv (Fin r) ℝ).symm fun j => v s j.succ - v s 0
  let total (s : A) := ∑ j, v s j
  let p (s : A) := (total s)⁻¹ • X s
  have tp (s : A) : 0 < total s := by
    obtain ⟨i,si⟩ := nonempty _ s.property
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (show i ≠ c from fun eq =>
      avoid _ s.property (eq ▸ si))
    apply Finset.sum_pos' _ ⟨j,Finset.mem_univ _,by simp [v,e,hj,si]⟩
    intro t _
    unfold v
    split <;> simp
  have base (s j) : P j (X s) = v s j - v s 0 := by
    induction j using Fin.cases with
    | zero => change (0 : ℝ) = _; rw [sub_self]
    | succ j => rfl
  have eval (s : A) (j) : L (c.succAbove j) (p s) = (total s)⁻¹ * ∑ k, (v s j - v s k) := by
    change L (e j) (p s) = _
    unfold p
    rw [map_smul,smul_eq_mul]
    have ne : e j ≠ c := Fin.succAbove_ne _ _
    simp only [L,if_neg ne,Function.leftInverse_invFun e.injective j]
    rw [sum_apply]
    change (total s)⁻¹ * ∑ k, (P j (X s) - P k (X s)) = _
    simp only [base,sub_sub_sub_cancel_right]
  have pos (s : A) (i) (si : i ∈ s.val) : 0 < L i (p s) := by
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ c from fun eq =>
      avoid _ s.property (eq ▸ si))
    obtain ⟨k,ne,hk⟩ := proper _ s.property
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ne
    rw [eval s j]
    apply mul_pos (inv_pos.mpr (tp s))
    have vj : v s j = 1 := if_pos si
    apply Finset.sum_pos' _ ⟨l,Finset.mem_univ _,by simp [v,e,hk,si]⟩
    intro t _
    rw [vj]
    unfold v
    split <;> simp
  have neg (s : A) (i) (ic : i ≠ c) (si : i ∉ s.val) : L i (p s) = -1 := by
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ic
    rw [eval s j,show v s j = 0 from if_neg si]
    simp only [zero_sub,Finset.sum_neg_distrib,mul_neg]
    exact congrArg Neg.neg (inv_mul_cancel₀ (tp s).ne')
  have signIff (s : A) (i) : i ∈ s.val ↔ 0 < L i (p s) := by
    refine ⟨pos s i,fun hi => ?_⟩
    by_cases ic : i = c
    · simp [L,ic] at hi
    by_contra no
    rw [neg s i ic no] at hi
    norm_num at hi
  refine ⟨p,L,?_,pos,neg,?_⟩
  · intro s t eq
    exact Subtype.ext (Finset.ext fun i => by rw [signIff s,signIff t,eq])
  intro s i si j
  suffices le : L j (p s) ≤ L i (p s) from
    ⟨le,fun eq => (signIff s j).mpr (by rw [eq]; exact pos s i si)⟩
  by_cases js : j ∈ s.val
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ c from fun eq =>
      avoid _ s.property (eq ▸ si))
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ c from fun eq =>
      avoid _ s.property (eq ▸ js))
    rw [eval s k,eval s l,show v s k = 1 from if_pos si,show v s l = 1 from if_pos js]
  exact (le_of_not_gt (mt (signIff s j).mpr js)).trans (pos s i si).le

end ClosedGrowth
end

section
/-! A localized cut which also preserves an external halfspace.
The exposed-point calculation follows polytopeCuts in ClosedGeometry. -/
open Set
namespace ClosedGrowth
theorem rayCut {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]
    (q : I → E) (i : I) (f : E →L[ℝ] ℝ) (neg : f (q i) < 0)
    (sep : ∀ j, i ≠ j → f (q i) < f (q j))
    (O : Set E) (op : IsOpen O) (mem : q i ∈ O) :
    ∃ H : Set E, (IsClosed H ∧ Convex ℝ H) ∧ q i ∉ H ∧
      (∀ z, 0 ≤ f z → z ∈ H) ∧ ∀ z ∈ convexHull ℝ (range q), z ∉ H → z ∈ O := by
  classical
  let K := convexHull ℝ (range q)
  have kc : IsCompact K := (finite_range q).isCompact_convexHull ℝ
  have expose : K ⊆ {z | z = q i ∨ f (q i) < f z} := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      by_cases h : i = j
      · exact Or.inl (congrArg q h.symm)
      · exact Or.inr (sep j h)
    · apply convex_iff_forall_pos.mpr
      rintro x hx y hy a b ha hb hab
      change _ = q i ∨ f (q i) < f (a • x + b • y)
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · left
        rw [← add_smul,hab,one_smul]
      · right
        nlinarith [mul_lt_mul_of_pos_left hy hb,congrArg (fun t => t * f (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,congrArg (fun t => t * f (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,mul_lt_mul_of_pos_left hy hb,
          congrArg (fun t => t * f (q i)) hab]
  have cutoff : ∃ r : ℝ, f (q i) < r ∧ ∀ z ∈ K, f z < r → z ∈ O := by
    rcases (K \ O).eq_empty_or_nonempty with ha|ha
    · refine ⟨0, neg, fun z hz _ => ?_⟩
      by_contra bad
      exact (Set.notMem_empty z) (ha ▸ (show z ∈ K \ O from ⟨hz,bad⟩))
    · obtain ⟨z,hz,hmin⟩ := (kc.diff op).exists_isMinOn ha f.continuous.continuousOn
      have ne : z ≠ q i := fun e => hz.2 (e.symm ▸ mem)
      refine ⟨f z, (expose hz.1).resolve_left ne, fun w hw hw' => ?_⟩
      by_contra bad
      exact hw'.not_ge (hmin (show w ∈ K \ O from ⟨hw,bad⟩))
  obtain ⟨r,hr,good⟩ := cutoff
  exact ⟨{z | min r 0 ≤ f z},⟨isClosed_le continuous_const f.continuous,
    convex_halfSpace_ge f.toLinearMap.isLinear _⟩,(lt_min hr neg).not_ge,
    fun _ h => (min_le_right _ _).trans h,
    fun z hz no => good z hz ((lt_of_not_ge no).trans_le (min_le_left _ _))⟩
end ClosedGrowth
end

section
/-! Selective enlargement preserving all patterns at a finite list of points. -/
open Metric Set
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C : Set (Finset (Fin n))}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A set of letters which may always be added when the resulting word
is a face. Additions never need to go beyond the original nerve. -/
def Addable (C : Set (Finset (Fin n))) (J : Finset (Fin n)) :=
  ∀ a ∈ C, ∀ b : Finset (Fin n), a ⊆ b → b ⊆ a ∪ J → (∃ u ∈ C, b ⊆ u) → b ∈ C

theorem enlargeFaces (U : Fin n → Set E)
    (code : ∀ x, ∃ a ∈ C, ∀ i, x ∈ U i → i ∈ a)
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i))
    (P : Set E) (finite : P.Finite) (J : Finset (Fin n)) :
    ∃ V : Fin n → Set E, (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (∀ i, U i ⊆ V i) ∧ (∀ i ∉ J, V i = U i) ∧
      (∀ i ∈ J, U i ⊆ interior (V i)) ∧
      (∀ x ∈ P, ∀ i, x ∈ V i → x ∈ U i) ∧
      ∀ x, ∃ a ∈ C, ∀ i, x ∈ V i → i ∈ a := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨U,geo,fun _ => Subset.rfl,fun _ _ => rfl,by simp,fun _ _ _ => id,?_⟩
    exact code
  | @insert i J hi ih =>
    obtain ⟨V,gv,uv,eq,op,fixed,face⟩ := ih
    let O : Set E := (⋃ a : Finset (Fin n), ⋃ (_ : a ∈ C), ⋃ (_ : i ∈ a),
      ⋂ j, ⋂ (_ : j ∉ a), (V j)ᶜ) ∩ (P \ U i)ᶜ
    have oo : IsOpen O :=
      (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
        isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
          (gv j).1.isClosed.isOpen_compl).inter (finite.sdiff.isClosed.isOpen_compl)
    have inO : V i ⊆ O := by
      intro x hx
      obtain ⟨a,ha,xa⟩ := face x
      exact ⟨mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,mem_iUnion.mpr ⟨xa i hx,
        mem_iInter₂.mpr fun j hj h => hj (xa j h)⟩⟩⟩,
        fun h => h.2 (fixed x h.1 i hx)⟩
    obtain ⟨δ,pos,sub⟩ := (gv i).1.exists_cthickening_subset_open oo inO
    let W := fun j => if j = i then cthickening δ (V i) else V j
    have keep (j) : V j ⊆ W j := by
      by_cases h : j = i
      · subst j
        simpa [W] using (self_subset_cthickening (δ := δ) (V i))
      · simp [W,h]
    refine ⟨W,?_,fun j => (uv j).trans (keep j),?_,?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · simp only [W,if_pos h]
        exact ⟨(gv i).1.cthickening,(gv i).2.cthickening δ⟩
      · simpa [W,h] using gv j
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      simp [W,hj.1,eq j hj.2]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simp only [W,ite_true]
        exact (uv _).trans ((self_subset_thickening pos _).trans
          (thickening_subset_interior_cthickening _ _))
      · exact (op j h).trans (interior_mono (keep j))
    · intro x hx j h
      by_cases e : j = i
      · subst j
        simp only [W,ite_true] at h
        exact Classical.byContradiction fun no => (sub h).2 ⟨hx,no⟩
      · exact fixed x hx j (by simpa [W,e] using h)
    · intro x
      by_cases hit : x ∈ cthickening δ (V i)
      · obtain ⟨a,h⟩ := mem_iUnion.mp (sub hit).1
        obtain ⟨ha,h⟩ := mem_iUnion.mp h
        obtain ⟨ia,h⟩ := mem_iUnion.mp h
        refine ⟨a,ha,?_⟩
        intro j hj
        by_cases e : j = i
        · exact e.symm ▸ ia
        · exact Classical.byContradiction fun no => mem_iInter₂.mp h j no (by simpa [W,e] using hj)
      · obtain ⟨a,ha,xa⟩ := face x
        refine ⟨a,ha,fun j hj => xa j ?_⟩
        by_cases e : j = i
        · exact (hit (by simpa [W,e] using hj)).elim
        · simpa [W,e] using hj

end ClosedGrowth
end

section
/-! Local cuts after selected fields gain interior. The parabola construction
is adapted from PythonProgrammer77, R3.restore.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R3.lean
-/
open Set Module
namespace ClosedGrowth
variable {n d : ℕ}

theorem interiorRestore {C B : Set (Finset (Fin n))} (he : ∅ ∈ B) (sub : B ⊆ C)
    (h : RealizableIn B d) (J : Finset (Fin n)) (ad : Addable C J)
    (ok : ∀ s ∈ C, ∃ b ∈ B, s ⊆ b ∧ ∀ t ∈ C, t ⊆ b → b ∩ J ⊆ t → t ∩ s ∈ C) :
    RealizableIn C (d+2) := by
  classical
  obtain ⟨W,hW,gW⟩ := compactModel he h
  choose b hb hsb safe using fun s : C => ok _ s.property
  choose p hp₀ using fun s : C => (hW (b s)).mp (hb s)
  have faces : ∀ x, ∃ a ∈ B, ∀ i, x ∈ W i → i ∈ a := by
    intro x
    obtain ⟨a,ha⟩ := pattern W x
    exact ⟨a,(hW a).mpr ⟨x,ha⟩,fun i => (ha i).mp⟩
  obtain ⟨U,gu,wu,eq,inside,fixed,face⟩ := enlargeFaces W faces gW (range p) (finite_range p) J
  have hp (s : C) (i) : p s ∈ U i ↔ i ∈ b s :=
    ⟨fun hi => (hp₀ s i).mp (fixed _ (mem_range_self s) i hi),
      fun hi => wu i ((hp₀ s i).mpr hi)⟩
  have geom (i) := And.intro (gu i).1.isClosed (gu i).2
  have legal (x) (w : Finset (Fin n)) (hw : ∀ i, x ∈ U i ↔ i ∈ w) : w ∈ C := by
    obtain ⟨a,ha⟩ := pattern W x
    obtain ⟨u,hu,xu⟩ := face x
    apply ad a (sub ((hW a).mpr ⟨x,ha⟩)) w (fun i hi => (hw i).mp (wu i ((ha i).mpr hi)))
      _ ⟨u,sub hu,fun i hi => xu i ((hw i).mpr hi)⟩
    intro i hi
    by_cases ij : i ∈ J
    · exact Finset.mem_union_right _ ij
    · exact Finset.mem_union_left _ ((ha i).mp (by rw [← eq i ij]; exact (hw i).mpr hi))
  let E := EuclideanSpace ℝ (Fin d)
  let F := E × ℝ × ℝ
  let t (s : C) : ℝ := ((Fintype.equivFin C s).val : ℝ)
  have inj : Function.Injective t := by
    intro s w hsw
    apply (Fintype.equivFin C).injective
    apply Fin.ext
    unfold t at hsw
    exact_mod_cast hsw
  let q : C → F := fun s => (p s,t s,(t s)^2)
  let L := ContinuousLinearMap.snd ℝ E (ℝ × ℝ)
  let X := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L
  let Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L
  let f := fun s => Y - (2 * t s) • X
  have sep (s w : C) (ne : s ≠ w) : f s (q s) < f s (q w) := by
    change (t s)^2 - 2 * t s * t s < (t w)^2 - 2 * t s * t w
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (inj.ne ne))]
  let P := ContinuousLinearMap.fst ℝ E (ℝ × ℝ)
  let O := fun s : C => (⋂ i, ⋂ (_ : i ∉ b s), P ⁻¹' (U i)ᶜ) ∩
    (⋂ i, ⋂ (_ : i ∈ b s ∩ J), P ⁻¹' interior (U i))
  have op (s) : IsOpen (O s) :=
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      (geom i).1.isOpen_compl.preimage P.continuous).inter
      (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
        isOpen_interior.preimage P.continuous)
  have mem (s) : q s ∈ O s :=
    ⟨mem_iInter₂.mpr fun i hi h => hi ((hp s i).mp h),
      mem_iInter₂.mpr fun i hi => inside i (Finset.mem_inter.mp hi).2
        ((hp₀ s i).mpr (Finset.mem_inter.mp hi).1)⟩
  obtain ⟨H,hH,out,locality⟩ := polytopeCuts q f sep O op mem
  let K := convexHull ℝ (range q)
  let V := fun i : Fin n => (K ∩ P ⁻¹' U i) ∩ ⋂ s : C, ⋂ (_ : i ∉ s.val), H s
  have reg (i) : IsClosed (V i) ∧ Convex ℝ (V i) :=
    ⟨(((finite_range q).isCompact_convexHull ℝ).isClosed.inter
        ((geom i).1.preimage P.continuous)).inter
        (isClosed_iInter fun s => isClosed_iInter fun _ => (hH s).1),
     ((convex_convexHull ℝ _).inter ((geom i).2.linear_preimage P.toLinearMap)).inter
        (convex_iInter fun s => convex_iInter fun _ => (hH s).2)⟩
  have cap (z : F) (hz : z ∈ K) (s : C) (hs : z ∉ H s) (i : Fin n) :
      z ∈ V i ↔ P z ∈ U i ∧ i ∈ s.val := by
    constructor
    · rintro ⟨⟨_,hi⟩,cut⟩
      exact ⟨hi,Classical.byContradiction fun bad => hs (mem_iInter₂.mp cut s bad)⟩
    · rintro ⟨hi,hm⟩
      exact ⟨⟨hz,hi⟩,mem_iInter₂.mpr fun w hw =>
        (locality z hz s hs).2 w (fun e => hw (e ▸ hm))⟩
  let e : EuclideanSpace ℝ (Fin (d+2)) ≃ₗ[ℝ] F :=
    LinearEquiv.ofFinrankEq _ _ (by simp [F,E,finrank_prod])
  refine ⟨fun i => e ⁻¹' V i, ?_, fun i =>
    ⟨(reg i).1.preimage e.toLinearMap.continuous_of_finiteDimensional,
     (reg i).2.linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    let s : C := ⟨a,ha⟩
    have hk : q s ∈ K := subset_convexHull ℝ _ (mem_range_self _)
    refine ⟨e.symm (q s), fun i => ?_⟩
    change e (e.symm (q s)) ∈ V i ↔ i ∈ s.val
    rw [e.apply_symm_apply,cap _ hk s (out s)]
    exact ⟨And.right,fun hi => ⟨(hp s i).mpr (hsb s hi),hi⟩⟩
  · rintro ⟨x,hx⟩
    let z := e x
    change ∀ i, z ∈ V i ↔ i ∈ a at hx
    by_cases hz : z ∈ K
    · obtain ⟨w,hw⟩ := pattern U (P z)
      have hwB := legal _ w hw
      by_cases h : ∀ s, z ∈ H s
      · have eq : a = w := Finset.ext fun i => (hx i).symm.trans
          (Iff.trans ⟨fun hi => hi.1.2, fun hi =>
            ⟨⟨hz,hi⟩,mem_iInter₂.mpr fun s _ => h s⟩⟩ (hw i))
        rw [eq]
        exact hwB
      · obtain ⟨s,hs⟩ := not_forall.mp h
        have le : w ⊆ b s := by
          intro i hi
          by_contra bad
          exact mem_iInter₂.mp (show z ∈ O s from (locality z hz s hs).1).1
            i bad ((hw i).mpr hi)
        have eq : a = w ∩ s.val := by
          ext i
          rw [← hx,cap _ hz s hs,Finset.mem_inter,hw]
        rw [eq]
        apply safe s w hwB le
        intro i hi
        exact (hw i).mp (interior_subset (mem_iInter₂.mp
          (show z ∈ O s from (locality z hz s hs).1).2 i hi))
    · have eq : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
        hz ((hx i).mpr hi).1.1
      rw [eq]; exact sub he


end ClosedGrowth
end

section
open Set Metric Filter
open scoped Classical Topology
namespace ClosedGrowth
variable {n : ℕ} {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]

/-- Move finitely many witnesses slightly and retain coverage of the
whole hull by the enlarged regions. -/
theorem smallShift (c : Fin n) (V W : Fin n → Set X)
    (gc : IsCompact (V c)) (cv : Convex ℝ (V c))
    (inside : ∀ i, V i ⊆ interior (W i))
    (cover : ∀ z ∈ V c, ∃ i, i ≠ c ∧ z ∈ V i)
    (a : I → Finset (Fin n)) (q : ℝ → I → X)
    (cont : ∀ s, Continuous (fun u => q u s))
    (old : ∀ s, q 0 s ∈ V c ∧ ∀ i ∈ a s, q 0 s ∈ V i) :
    ∃ u : ℝ, 0 < u ∧ (∀ s, ∀ i ∈ a s, q u s ∈ interior (W i)) ∧
      ∀ z ∈ convexHull ℝ (range (q u)), z ∈ W c ∧ ∃ i, i ≠ c ∧ z ∈ W i := by
  let O := interior (W c) ∩ ⋃ i, ⋃ (_ : i ≠ c), interior (W i)
  have op : IsOpen O := isOpen_interior.inter
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior)
  have sub : V c ⊆ O := by
    intro z hz
    obtain ⟨i,ne,hi⟩ := cover z hz
    exact ⟨inside c hz,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨ne,inside i hi⟩⟩⟩
  obtain ⟨δ,pos,near⟩ := gc.exists_cthickening_subset_open op sub
  have ok : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ s, q u s ∈ cthickening δ (V c) ∧
      ∀ i ∈ a s, q u s ∈ interior (W i) := by
    apply eventually_all.mpr
    intro s
    have h := (cont s).continuousAt.continuousWithinAt (x := 0) (s := Ioi 0)
    apply Eventually.and
    · exact (h.eventually (isOpen_thickening.eventually_mem
        (self_subset_thickening pos _ (old s).1))).mono fun _ ht =>
          thickening_subset_cthickening _ _ ht
    · apply eventually_all.mpr
      intro i
      by_cases hi : i ∈ a s
      · exact (h.eventually (isOpen_interior.eventually_mem
          (inside i ((old s).2 i hi)))).mono fun _ hz _ => hz
      exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨u,good,up⟩ := (ok.and self_mem_nhdsWithin).exists
  refine ⟨u,up,fun s => (good s).2,?_⟩
  have hull : convexHull ℝ (range (q u)) ⊆ cthickening δ (V c) :=
    convexHull_min (range_subset_iff.mpr fun s => (good s).1) (cv.cthickening δ)
  intro z hz
  obtain ⟨hc,rest⟩ := near (hull hz)
  obtain ⟨i,hi⟩ := mem_iUnion.mp rest
  obtain ⟨ne,mem⟩ := mem_iUnion.mp hi
  exact ⟨interior_subset hc,i,ne,interior_subset mem⟩

/-- Cut only outside the prescribed letters. Each cut leaves a specified
halfspace untouched for use by witnesses outside the marker. -/
theorem clipProtected (c : Fin n) (W : Fin n → Set X)
    (geo : ∀ i, IsClosed (W i) ∧ Convex ℝ (W i))
    (a : I → Finset (Fin n)) (q : I → X)
    (live : ∀ s, ∃ i ∈ a s, i ≠ c)
    (avoid : ∀ s, ∃ i, i ≠ c ∧ i ∉ a s)
    (inside : ∀ s, ∀ i ∈ a s, q s ∈ interior (W i))
    (cover : ∀ z ∈ convexHull ℝ (range q), z ∈ W c ∧ ∃ i, i ≠ c ∧ z ∈ W i)
    (f : I → Fin n → X →L[ℝ] ℝ)
    (separate : ∀ s i, i ≠ c → i ∉ a s →
      f s i (q s) < 0 ∧ ∀ t, s ≠ t → f s i (q s) < f s i (q t)) :
    ∃ V : Fin n → Set X, (∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) ∧
      (∀ i, V i ⊆ W i) ∧ (∀ z ∈ V c, ∃ i, i ≠ c ∧ z ∈ V i) ∧
      (∀ s i, q s ∈ V i ↔ i ∈ insert c (a s)) ∧
      ∀ z i, i ≠ c → z ∈ W i → (∀ s, i ∉ a s → 0 ≤ f s i z) → z ∈ V i := by
  classical
  let K := convexHull ℝ (range q)
  have inj : Function.Injective q := by
    intro s t eq
    obtain ⟨i,ic,si⟩ := avoid s
    by_contra ne
    exact ((separate s i ic si).2 t ne).ne (congrArg (f s i) eq)
  obtain ⟨N,hn,dis⟩ := (finite_range q).t2_separation
  let O := fun s => N (q s) ∩ ⋂ i, ⋂ (_ : i ∈ a s), interior (W i)
  have op (s) : IsOpen (O s) := (hn _).2.inter (isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_interior)
  have mem (s) : q s ∈ O s := ⟨(hn _).1,mem_iInter₂.mpr (inside s)⟩
  have cuts (s) (i) : ∃ H : Set X, (IsClosed H ∧ Convex ℝ H) ∧
      (i ≠ c → i ∉ a s → q s ∉ H) ∧ (i ∈ a s → H = univ) ∧
      (∀ z, 0 ≤ f s i z → z ∈ H) ∧ ∀ z ∈ K, z ∉ H → z ∈ O s := by
    by_cases bad : i ≠ c ∧ i ∉ a s
    · obtain ⟨neg,sep⟩ := separate s i bad.1 bad.2
      obtain ⟨H,hg,hq,save,loc⟩ := rayCut q s (f s i) neg sep (O s) (op s) (mem s)
      exact ⟨H,hg,fun _ _ => hq,fun h => (bad.2 h).elim,save,loc⟩
    exact ⟨univ,⟨isClosed_univ,convex_univ⟩,fun ic si => (bad ⟨ic,si⟩).elim,
      fun _ => rfl,fun _ _ => trivial,fun _ _ h => (h trivial).elim⟩
  choose H hg out safe save loc using cuts
  let V := fun i => if i = c then K else W i ∩ ⋂ s, H s i
  have vc : V c = K := if_pos rfl
  have other (i) (ic : i ≠ c) : V i = W i ∩ ⋂ s, H s i := if_neg ic
  have retain (z) (hz : z ∈ K) (s) (zs : z ∈ O s) (i) (ic : i ≠ c) (si : i ∈ a s) :
      z ∈ V i := by
    rw [other i ic]
    refine ⟨interior_subset (mem_iInter₂.mp zs.2 i si),mem_iInter.mpr fun t => ?_⟩
    by_cases eq : s = t
    · subst t
      rw [safe s i si]
      trivial
    by_contra no
    exact disjoint_left.mp (dis (mem_range_self s) (mem_range_self t) (inj.ne eq))
      zs.1 (loc t i z hz no).1
  refine ⟨V,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases ic : i = c
    · rw [ic,vc]
      exact ⟨((finite_range q).isCompact_convexHull ℝ).isClosed,convex_convexHull ℝ _⟩
    rw [other i ic]
    exact ⟨(geo i).1.inter (isClosed_iInter fun s => (hg s i).1),
      (geo i).2.inter (convex_iInter fun s => (hg s i).2)⟩
  · intro i
    by_cases ic : i = c
    · rw [ic,vc]
      exact fun _ hz => (cover _ hz).1
    rw [other i ic]
    exact inter_subset_left
  · rw [vc]
    intro z hz
    obtain ⟨i,ic,wi⟩ := (cover z hz).2
    by_cases keep : ∀ s, z ∈ H s i
    · exact ⟨i,ic,by rw [other i ic]; exact ⟨wi,mem_iInter.mpr keep⟩⟩
    obtain ⟨s,no⟩ := not_forall.mp keep
    obtain ⟨j,sj,jc⟩ := live s
    exact ⟨j,jc,retain z hz s (loc s i z hz no) j jc sj⟩
  · intro s i
    have qk : q s ∈ K := subset_convexHull ℝ _ (mem_range_self _)
    by_cases ic : i = c
    · rw [ic,vc]
      exact iff_of_true qk (Finset.mem_insert_self _ _)
    rw [Finset.mem_insert,or_iff_right ic]
    refine ⟨fun hv => ?_,retain _ qk s (mem s) i ic⟩
    rw [other i ic] at hv
    exact Classical.byContradiction fun no => out s i ic no (mem_iInter.mp hv.2 s)
  · intro z i ic wi good
    rw [other i ic]
    refine ⟨wi,mem_iInter.mpr fun s => ?_⟩
    by_cases si : i ∈ a s
    · rw [safe s i si]
      trivial
    exact save s i z (good s si)

end ClosedGrowth
end

section
open Set Module
open scoped Classical
namespace ClosedGrowth
variable {r d : ℕ} {C B : Set (Finset (Fin (r+2)))}

/-- Every nonempty word off the marker can be placed in the same extra
coordinates used to separate the required words on the marker. -/
theorem markerBound (c : Fin (r+2)) (he : ∅ ∈ B) (bc : B ⊆ C)
    (h : RealizableIn B d) (nf : Finset.univ ∉ C) (miss : {c} ∉ C)
    (hole : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C → t = {c})
    (proper : (Finset.univ.erase c) ∉ C)
    (keep : ∀ a ∈ C, c ∈ a → ∃ b ∈ B, a ⊆ b) :
    RealizableIn C (d+r) := by
  classical
  let D := {a ∈ C | c ∉ a ∧ a.Nonempty}
  have live (a) (ha : a ∈ D) := ha.2.2
  have avoid (a) (ha : a ∈ D) := ha.2.1
  have free (a) (ha : a ∈ D) (b) (ba : b ⊆ a) : b ∈ C := by
    by_contra no
    rw [hole a ha.1 b ba no] at ba
    exact ha.2.1 (Finset.singleton_subset_iff.mp ba)
  have absent (a) (ha : a ∈ D) : ∃ j, j ≠ c ∧ j ∉ a := by
    by_contra! all
    apply proper
    apply free a ha
    exact fun j hj => all j (Finset.mem_erase.mp hj).1
  obtain ⟨p,L,inj,pos,neg,score⟩ := faceScores c D live avoid absent
  obtain ⟨q,F,_,separate⟩ := bend p inj L c Subtype.val pos neg
  let E := EuclideanSpace ℝ (Fin d)
  let G := EuclideanSpace ℝ (Fin r)
  let X := E × G
  let y (a) := if ha : a ∈ D then p ⟨a,ha⟩ else 0
  have sy (a) (ha : a ∈ D) : y a = p ⟨a,ha⟩ := dif_pos ha
  obtain ⟨U,V,hu,_,gv,old,external,legal⟩ := scoreFields he nf bc h live free
    (fun i => (L i).toLinearMap) y (fun a ha i hi j => by
      rw [sy a ha]
      exact score ⟨a,ha⟩ i hi j)
  obtain ⟨o,oe⟩ := (hu _).mp he
  let v (a : D) : X := (0,p a)
  have label (a : D) (i) : v a ∈ V i ↔ i ∈ a.val := by
    have e := external a.val a.property i
    rw [sy a.val a.property] at e
    exact e
  have faces : ∀ z, ∃ a ∈ C, ∀ i, z ∈ V i → i ∈ a := by
    intro z
    obtain ⟨a,ha⟩ := pattern V z
    exact ⟨a,legal z a ha,fun i => (ha i).mp⟩
  let P := insert (o,(0 : G)) (range v)
  obtain ⟨W,gw,vw,_,inner,fixed,nerve⟩ := enlargeFaces V faces gv P
    ((finite_range v).insert _) Finset.univ
  have cover (z) (hz : z ∈ V c) : ∃ i, i ≠ c ∧ z ∈ V i := by
    obtain ⟨a,ha⟩ := pattern V z
    by_contra! no
    have eq : a = {c} := by
      ext i
      rw [← ha,Finset.mem_singleton]
      exact ⟨fun h => Classical.byContradiction fun ne => no i ne h,fun e => e.symm ▸ hz⟩
    exact miss (eq ▸ legal z a ha)
  let I := {s : D // insert c s.val ∈ C}
  have anchor (s : I) : ∃ x, ∀ i ∈ insert c s.val.val, x ∈ U i := by
    obtain ⟨b,hb,sb⟩ := keep _ s.property (Finset.mem_insert_self _ _)
    obtain ⟨x,hx⟩ := (hu _).mp hb
    exact ⟨x,fun i hi => (hx i).mpr (sb hi)⟩
  choose x hx using anchor
  let z (u : ℝ) (s : I) : X := (x s,u • q s.val)
  let a (s : I) := s.val.val
  have start (s : I) : z 0 s ∈ V c ∧ ∀ i ∈ a s, z 0 s ∈ V i := by
    simp only [z,zero_smul,old]
    exact ⟨hx s c (Finset.mem_insert_self _ _),fun i hi => hx s i (Finset.mem_insert_of_mem hi)⟩
  obtain ⟨u,up,near,hull⟩ := smallShift c V W (gv c).1 (gv c).2
    (fun i => inner i (Finset.mem_univ _)) cover a z (fun s => by unfold z; fun_prop) start
  let f (s : I) (i) := (F s.val i).comp (ContinuousLinearMap.snd ℝ E G)
  have sep (s : I) (i) (ic : i ≠ c) (si : i ∉ a s) :
      f s i (z u s) < 0 ∧ ∀ t, s ≠ t → f s i (z u s) < f s i (z u t) := by
    obtain ⟨eq,lt,_⟩ := separate s.val i ic si
    have ev (t : I) : f s i (z u t) = u * F s.val i (q t.val) :=
      map_smul (F s.val i) u _
    rw [ev,eq]
    refine ⟨by linarith,fun t ne => ?_⟩
    rw [ev]
    exact mul_lt_mul_of_pos_left (lt t.val (fun e => ne (Subtype.ext e))) up
  have alive (s : I) : ∃ i ∈ a s, i ≠ c := by
    obtain ⟨i,hi⟩ := live _ s.val.property
    exact ⟨i,hi,fun eq => avoid _ s.val.property (eq ▸ hi)⟩
  obtain ⟨R,gr,rw',covered,onMark,save⟩ := clipProtected c W
    (fun i => ⟨(gw i).1.isClosed,(gw i).2⟩) a (z u) alive
    (fun s => absent _ s.val.property) near hull f sep
  let e : EuclideanSpace ℝ (Fin (d+r)) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,E,G,finrank_prod])
  refine ⟨fun i => e ⁻¹' R i,?_,fun i =>
    ⟨(gr i).1.preimage e.toLinearMap.continuous_of_finiteDimensional,
      (gr i).2.linear_preimage e.toLinearMap⟩⟩
  intro t
  constructor
  · intro ht
    suffices h : ∃ w, ∀ i, w ∈ R i ↔ i ∈ t by
      obtain ⟨w,hw⟩ := h
      exact ⟨e.symm w,fun i => by rw [mem_preimage,e.apply_symm_apply]; exact hw i⟩
    by_cases ct : c ∈ t
    · have ins := Finset.insert_erase ct
      have ne : (t.erase c).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun eq => by
        rw [eq] at ins
        apply miss
        change insert c ∅ ∈ C
        rwa [ins])
      have off : t.erase c ∈ C := by
        by_contra no
        exact Finset.notMem_erase c t ((hole t ht _ (Finset.erase_subset _ _) no).symm ▸
          Finset.mem_singleton_self c)
      let s : I := ⟨⟨t.erase c,off,Finset.notMem_erase _ _,ne⟩,by change insert c (t.erase c) ∈ C; rwa [ins]⟩
      refine ⟨z u s,fun i => ?_⟩
      rw [onMark]
      exact Iff.of_eq (congrArg (fun b : Finset _ => i ∈ b) ins)
    rcases t.eq_empty_or_nonempty with rfl | nt
    · refine ⟨(o,0),fun i => iff_of_false (fun h => ?_) (Finset.notMem_empty _)⟩
      exact Finset.notMem_empty i ((oe i).mp ((old o i).mp
        (fixed _ (mem_insert _ _) i (rw' i h))))
    let b : D := ⟨t,ht,ct,nt⟩
    refine ⟨v b,fun i => ⟨fun h => (label b i).mp
      (fixed _ (mem_insert_of_mem _ (mem_range_self b)) i (rw' i h)),fun hi => ?_⟩⟩
    have ic : i ≠ c := fun eq => ct (eq ▸ hi)
    exact save _ i ic (vw i ((label b i).mpr hi)) fun s si =>
      ((separate s.val i ic si).2.2 b hi).le
  · rintro ⟨w,hw⟩
    obtain ⟨b,hb,wb⟩ := nerve (e w)
    have tb : t ⊆ b := fun i hi => wb i (rw' i ((hw i).mpr hi))
    by_contra no
    have eq := hole b hb t tb no
    obtain ⟨i,ic,hi⟩ := covered (e w) ((hw c).mpr (by rw [eq]; simp))
    exact ic (Finset.mem_singleton.mp (eq ▸ (hw i).mp hi))

end ClosedGrowth
end

section
/-! The set-pairs inequality by conditioning on the first letter.
The ground set can exceed the union of either pair. -/
namespace ClosedGrowth
open Finset
open scoped Classical
variable {α ι : Type} [DecidableEq α]

noncomputable def mass (a b : Finset α) : ℝ :=
  1 / ((a.card + b.card).choose a.card : ℝ)

lemma massErase (U a b : Finset α) (au : a ⊆ U) (bu : b ⊆ U)
    (ab : Disjoint a b) (an : a.Nonempty) :
    ∑ x ∈ U, (if x ∉ b then mass (a.erase x) b else 0) = (U.card : ℝ) * mass a b := by
  let w : ℝ := 1 / (((a.card - 1) + b.card).choose (a.card - 1) : ℝ)
  have split : U \ b = a ∪ (U \ (a ∪ b)) := by
    ext x
    simp only [mem_sdiff,mem_union]
    have h := fun h : x ∈ a => disjoint_left.mp ab h
    have j := fun h : x ∈ a => au h
    tauto
  rw [← sum_filter,show U.filter (fun x => x ∉ b) = U \ b by ext; simp,split,
    sum_union (show Disjoint a (U \ (a ∪ b)) from disjoint_left.mpr
      fun _ hx hy => (mem_sdiff.mp hy).2 (mem_union_left _ hx))]
  have first : ∑ x ∈ a, mass (a.erase x) b = ∑ _x ∈ a, w := by
    apply sum_congr rfl
    intro x hx
    simp only [mass,w,card_erase_of_mem hx]
  have last : ∑ x ∈ U \ (a ∪ b), mass (a.erase x) b =
      ∑ _x ∈ U \ (a ∪ b), mass a b := by
    apply sum_congr rfl
    intro x hx
    rw [erase_eq_of_notMem (fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h))]
  have le := card_le_card (union_subset au bu)
  rw [card_union_of_disjoint ab] at le
  rw [first,last,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset
    (union_subset au bu),card_union_of_disjoint ab,Nat.cast_sub le]
  have k : (a.card : ℝ) * w = ((a.card + b.card : ℕ) : ℝ) * mass a b := by
    unfold w mass
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr an).ne'
    rw [hm,Nat.succ_sub_one,Nat.succ_add]
    have h1 := Nat.choose_pos (show m ≤ m + b.card by omega)
    have h2 := Nat.choose_pos (show m.succ ≤ (m + b.card).succ by omega)
    have h3 : (0 : ℝ) < ((m + b.card).choose m : ℝ) := by exact_mod_cast h1
    have h4 : (0 : ℝ) < ((m + b.card).succ.choose m.succ : ℝ) := by exact_mod_cast h2
    rw [mul_one_div,mul_one_div,div_eq_div_iff h3.ne' h4.ne',mul_comm]
    exact_mod_cast (Nat.add_one_mul_choose_eq (m+b.card) m).symm
  rw [k,sub_mul]
  linarith

theorem setPairs (U : Finset α) (I : Finset ι) (A B : ι → Finset α)
    (inside : ∀ i ∈ I, A i ⊆ U ∧ B i ⊆ U)
    (own : ∀ i ∈ I, Disjoint (A i) (B i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ A i, x ∈ B j) :
    ∑ i ∈ I, mass (A i) (B i) ≤ 1 := by
  classical
  induction U using Finset.strongInductionOn generalizing I A B with
  | _ U ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨i₀,hi₀⟩
    · simp
    by_cases empty : ∃ i ∈ I, A i = ∅
    · obtain ⟨i,hi,ai⟩ := empty
      have eq : I = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi,by
        intro j hj
        by_contra ne
        obtain ⟨x,hx,_⟩ := cross i hi j hj (Ne.symm ne)
        simp [ai] at hx⟩
      simp [eq,ai,mass]
    push Not at empty
    have pos : (0 : ℝ) < U.card := by
      exact_mod_cast card_pos.mpr ((empty i₀ hi₀).mono
        (inside i₀ hi₀).1)
    apply le_of_mul_le_mul_left _ pos
    rw [mul_one,mul_sum]
    calc
      _ = ∑ i ∈ I, ∑ x ∈ U, if x ∉ B i then mass ((A i).erase x) (B i) else 0 := by
        apply sum_congr rfl
        intro i hi
        exact (massErase U _ _ (inside i hi).1 (inside i hi).2 (own i hi)
          (empty i hi)).symm
      _ ≤ ∑ _x ∈ U, (1 : ℝ) := by
        rw [sum_comm]
        apply sum_le_sum
        intro x hx
        rw [← sum_filter]
        apply ih (U.erase x) (erase_ssubset hx) _ (fun i => (A i).erase x) B
        · intro i hi
          obtain ⟨hi,xi⟩ := mem_filter.mp hi
          exact ⟨erase_subset_erase _ (inside i hi).1,subset_erase.mpr ⟨(inside i hi).2,xi⟩⟩
        · intro i hi
          exact (own i (mem_filter.mp hi).1).mono_left (erase_subset _ _)
        · intro i hi j hj ne
          obtain ⟨y,ya,yb⟩ := cross i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
          exact ⟨y,mem_erase.mpr ⟨fun e => (mem_filter.mp hj).2 (e ▸ yb),ya⟩,yb⟩
      _ = _ := by simp

/-- Uniform bound when at most m letters can occur in any pair. -/
theorem pairCount (U : Finset α) (I : Finset ι) (A B : ι → Finset α) (m : ℕ)
    (inside : ∀ i ∈ I, A i ⊆ U ∧ B i ⊆ U)
    (own : ∀ i ∈ I, Disjoint (A i) (B i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ A i, x ∈ B j)
    (size : ∀ i ∈ I, (A i).card + (B i).card ≤ m) :
    I.card ≤ m.choose (m/2) := by
  have hp : (0 : ℝ) < (m.choose (m/2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m/2 ≤ m by omega)
  have h : ∑ _i ∈ I, 1 / (m.choose (m/2) : ℝ) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (setPairs U I A B inside own cross)
    intro i hi
    unfold mass
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.choose_pos (Nat.le_add_right (A i).card (B i).card)
    · exact_mod_cast (Nat.choose_le_choose (A i).card (size i hi)).trans
        (Nat.choose_le_middle _ m)
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ hp,one_mul] at h
  exact_mod_cast h

/-- Deleting a shared core and one private letter from each maximum. -/
theorem tagCount [Fintype α] (F : Finset (Finset α)) (s : Finset α)
    (tag : ∀ M ∈ F, ∃ i ∈ M, s ⊆ M.erase i ∧
      ∀ N ∈ F, M.erase i ⊆ N → N = M) :
    F.card ≤ (Fintype.card α - s.card - 1).choose ((Fintype.card α - s.card - 1)/2) := by
  classical
  by_cases h : Nonempty α
  · let _ : Inhabited α := Classical.inhabited_of_nonempty h
    choose! i hi rest using tag
    apply pairCount univ F (fun M => M.erase (i M) \ s) (fun M => Mᶜ)
    · exact fun _ _ => ⟨subset_univ _,subset_univ _⟩
    · intro M _
      exact disjoint_left.mpr fun x hx xc => (mem_compl.mp xc)
        (mem_erase.mp (mem_sdiff.mp hx).1).2
    · intro M hm N hn ne
      by_contra! no
      apply ne.symm
      apply (rest M hm).2 N hn
      intro x hx
      by_cases xs : x ∈ s
      · exact (erase_subset _ _ ((rest N hn).1 xs))
      exact not_not.mp (fun xn => no x (mem_sdiff.mpr ⟨hx,xs⟩) (mem_compl.mpr xn))
    · intro M hm
      have a := card_le_card (rest M hm).1
      have b := card_le_univ M
      rw [card_sdiff_of_subset (rest M hm).1,card_compl]
      have c := card_erase_add_one (hi M hm)
      omega
  · have emp : F = ∅ := eq_empty_iff_forall_notMem.mpr fun M hm =>
      h ⟨(tag M hm).choose⟩
    simp [emp]

end ClosedGrowth
end

section
/-!
A last missed maximal word. A compact convex restriction that misses
some disjoint compact targets can be enlarged to miss exactly one.
The other targets do not need to be convex.
-/
open Set
namespace ClosedGrowth

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]

theorem lastMiss (F : I → Set E) (compact : ∀ i, IsCompact (F i))
    (inh : ∀ i, (F i).Nonempty) (apart : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (S : Set E) (sc : IsCompact S) (sv : Convex ℝ S) (sn : S.Nonempty)
    (miss : ∃ i, Disjoint S (F i)) :
    ∃ K : Set E, S ⊆ K ∧ IsCompact K ∧ Convex ℝ K ∧
      ∃ i, Disjoint K (F i) ∧ ∀ j, j ≠ i → (K ∩ F j).Nonempty := by
  classical
  let M (K : Set E) := {i | Disjoint K (F i)}
  let A : Set (Set I) := {T | T.Nonempty ∧
    ∃ K : Set E, S ⊆ K ∧ IsCompact K ∧ Convex ℝ K ∧ M K = T}
  have an : A.Nonempty := ⟨M S,miss,S,Subset.rfl,sc,sv,rfl⟩
  obtain ⟨T,minimal⟩ := (Set.toFinite A).exists_minimal an
  obtain ⟨⟨a,ha⟩,K,sk,kc,kv,rfl⟩ := minimal.1
  have kn := sn.mono sk
  let W := ⋃ i ∈ M K, F i
  have wc : IsCompact W := (Set.toFinite (M K)).isCompact_biUnion fun i _ => compact i
  have wn : W.Nonempty := (inh a).mono (subset_biUnion_of_mem ha)
  obtain ⟨⟨z,w⟩,⟨zw,wk⟩,best⟩ := (wc.prod kc).exists_isMinOn (wn.prod kn)
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨i,im,zi⟩ := mem_iUnion₂.mp zw
  have pos : 0 < dist z w := dist_pos.mpr fun e =>
    disjoint_left.mp (show Disjoint K (F i) from im) wk (e ▸ zi)
  let D := convexHull ℝ (insert z K)
  have kd : K ⊆ D := (subset_insert z K).trans (subset_convexHull ℝ _)
  have dc : IsCompact D := by
    unfold D
    rw [show insert z K = K ∪ {z} by ext; simp]
    exact compactPlus kc kv (finite_singleton _)
  have first (v : E) (vd : v ∈ D) (vw : v ∈ W) : v = z := by
    unfold D at vd
    rw [convexHull_insert kn,convexHull_eq_self.mpr kv,convexJoin_singleton_left] at vd
    obtain ⟨y,yk,b,c,hb,hc,sum,eq⟩ := mem_iUnion₂.mp vd
    by_cases h : c = 0
    · have one : b = 1 := by linarith
      simpa [h,one] using eq.symm
    have le : dist z w ≤ dist v (b • w + c • y) :=
      best (show (v,b • w + c • y) ∈ W ×ˢ K from ⟨vw,kv wk yk hb hc sum⟩)
    rw [← eq,dist_eq_norm (b • z + c • y),add_sub_add_right_eq_sub,
      ← smul_sub,norm_smul,Real.norm_of_nonneg hb,← dist_eq_norm] at le
    exact ((mul_lt_of_lt_one_left pos (show b < 1 by
      linarith [lt_of_le_of_ne hc (Ne.symm h)])).not_ge le).elim
  refine ⟨K,sk,kc,kv,i,im,?_⟩
  intro j ji
  by_contra lost
  have jm : j ∈ M K := disjoint_left.mpr fun v vk vj => lost ⟨v,vk,vj⟩
  have jd : j ∈ M D := by
    apply disjoint_left.mpr
    intro v vd vj
    have vz := first v vd (mem_iUnion₂.mpr ⟨j,jm,vj⟩)
    exact disjoint_left.mp (apart j i ji) (vz ▸ vj) zi
  have md : M D ∈ A := ⟨⟨j,jd⟩,D,sk.trans kd,dc,convex_convexHull ℝ _,rfl⟩
  have back : M K ⊆ M D := minimal.2 md fun l hl =>
    (show Disjoint D (F l) from hl).mono_left kd
  exact disjoint_left.mp (show Disjoint D (F i) from back im)
    (subset_convexHull ℝ _ (mem_insert z K)) zi

end ClosedGrowth
end

section
/-!
Euler cancellation for missing words, excerpted from PythonProgrammer77's
R1.H1.R2. The retention theorem uses it after enlarging a convex section.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R1.H1.R2.lean
-/
open Set Module
namespace ClosedGrowth
variable {n d : ℕ}

open scoped Classical

lemma cancel (H : Finset (Finset (Fin n))) (i : Fin n)
    (down : ∀ t ∈ H, t.erase i ∈ H) (up : ∀ t ∈ H, insert i t ∈ H) :
    ∑ t ∈ H, (-1 : ℤ)^t.card = 0 := by
  let flip (t : Finset (Fin n)) := if i ∈ t then t.erase i else insert i t
  refine Finset.sum_involution (fun t _ => flip t) ?_ ?_ ?_ ?_
  · intro t _
    unfold flip
    by_cases h : i ∈ t
    · rw [if_pos h,← Finset.card_erase_add_one h,pow_succ]
      ring
    · rw [if_neg h,Finset.card_insert_of_notMem h,pow_succ]
      ring
  · intro t _ _ eq
    by_cases h : i ∈ t
    · have bad : i ∉ flip t := by simp [flip,h]
      exact bad (eq.symm ▸ h)
    · have bad : i ∈ flip t := by simp [flip,h]
      exact h (eq ▸ bad)
  · intro t ht
    unfold flip
    split
    · exact down _ ht
    · exact up _ ht
  · intro t _
    by_cases h : i ∈ t
    · simp [flip,h,Finset.insert_erase h]
    · simp [flip,h,Finset.erase_insert h]

section Geometry
variable {E : Type}
variable (U : Fin n → Set E) (s : Finset (Fin n))

lemma mem_hits {P : Set E} {t : Finset (Fin n)} :
    t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) ↔ s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j := by
  classical
  simp

lemma mono_hits {P Q : Set E} (pq : P ⊆ Q) : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ Q, ∀ j ∈ t, x ∈ U j) := by
  intro t ht
  obtain ⟨st,x,hx,h⟩ := (mem_hits U s).mp ht
  exact (mem_hits U s).mpr ⟨st,x,pq hx,h⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Count intersections on the two sides of a hyperplane. Any convex
intersection seen on both closed sides is seen on the section. -/
lemma splitSum (g : ∀ i, Convex ℝ (U i)) (P : Set E) (hp : Convex ℝ P)
    (f : E →L[ℝ] ℝ) (z : ℝ) :
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) +
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x = z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) =
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x ≤ z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) +
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | z ≤ f x}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) := by
  let L := P ∩ {x | f x ≤ z}
  let R := P ∩ {x | z ≤ f x}
  let Q := P ∩ {x | f x = z}
  have un : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) ∪ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
    apply Finset.Subset.antisymm _ (Finset.union_subset
      (mono_hits U s inter_subset_left) (mono_hits U s inter_subset_left))
    intro t ht
    obtain ⟨st,x,hx,h⟩ := (mem_hits U s).mp ht
    apply Finset.mem_union.mpr
    rcases le_total (f x) z with low|high
    · exact Or.inl ((mem_hits U s).mpr ⟨st,x,⟨hx,low⟩,h⟩)
    · exact Or.inr ((mem_hits U s).mpr ⟨st,x,⟨hx,high⟩,h⟩)
  have both : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ Q, ∀ j ∈ t, x ∈ U j) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) ∩ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
    apply Finset.Subset.antisymm
    · intro t ht
      obtain ⟨st,x,⟨hx,he⟩,h⟩ := (mem_hits U s).mp ht
      change f x = z at he
      exact Finset.mem_inter.mpr ⟨(mem_hits U s).mpr ⟨st,x,⟨hx,he.le⟩,h⟩,
        (mem_hits U s).mpr ⟨st,x,⟨hx,he.ge⟩,h⟩⟩
    · intro t ht
      obtain ⟨hl,hr⟩ := Finset.mem_inter.mp ht
      obtain ⟨st,x,⟨hx,lo⟩,ux⟩ := (mem_hits U s).mp hl
      obtain ⟨_,y,⟨hy,hi⟩,uy⟩ := (mem_hits U s).mp hr
      obtain ⟨w,hw,eq⟩ := (convex_segment x y).isPreconnected.intermediate_value
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
        f.continuous.continuousOn (show z ∈ Icc (f x) (f y) from ⟨lo,hi⟩)
      exact (mem_hits U s).mpr ⟨st,w,⟨hp.segment_subset hx hy hw,eq⟩,
        fun j hj => (g j).segment_subset (ux _ hj) (uy _ hj) hw⟩
  rw [un,show (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x = z}), ∀ j ∈ t, x ∈ U j) = _ from both]
  exact Finset.sum_union_inter

/-- An alternating sum with all compatible indices vanishes when the
sets indexed outside s cover P. Induct on the set of intersections. -/
theorem coverSum (g : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (P : Set E) (pc : IsCompact P) (pv : Convex ℝ P)
    (incl : ∀ x ∈ P, ∀ i ∈ s, x ∈ U i) (cov : ∀ x ∈ P, ∃ i ∉ s, x ∈ U i) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card = 0 := by
  classical
  suffices main : ∀ k : ℕ, ∀ D : Set E, ((Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)).card ≤ k → D ⊆ P →
      IsCompact D → Convex ℝ D → ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card = 0 from
    main _ P le_rfl (Set.Subset.refl _) pc pv
  intro k
  induction k with
  | zero =>
    intro D num _ _ _
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero num),Finset.sum_empty]
  | succ k ih =>
    intro D num dp dc dv
    rcases D.eq_empty_or_nonempty with rfl|⟨x,dx⟩
    · simp
    obtain ⟨i,is',xi⟩ := cov x (dp dx)
    have down (t) (ht : t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)) : t.erase i ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j) := by
      obtain ⟨st,y,hy,h⟩ := (mem_hits U s).mp ht
      exact (mem_hits U s).mpr ⟨Finset.subset_erase.mpr ⟨st,is'⟩,y,hy,
        fun j hj => h j (Finset.mem_of_mem_erase hj)⟩
    by_cases up : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j), insert i t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)
    · exact cancel _ i down up
    push Not at up
    obtain ⟨t,ht,miss⟩ := up
    obtain ⟨st,y,dy,uy⟩ := (mem_hits U s).mp ht
    let A := D ∩ ⋂ j ∈ t, U j
    have dis : Disjoint A (U i) := by
      apply Set.disjoint_left.mpr
      rintro w ⟨dw,uw⟩ wi
      apply miss
      refine (mem_hits U s).mpr ⟨st.trans (Finset.subset_insert _ _),w,dw,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact wi
      · exact mem_iInter₂.mp uw _ hj
    have ac : IsCompact A := dc.inter_right
      (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1)
    have av : Convex ℝ A := dv.inter (convex_iInter fun j => convex_iInter fun _ => (g j).2)
    obtain ⟨f,z,z',lo,lt,hi⟩ := geometric_hahn_banach_compact_closed av ac (g i).2 (g i).1 dis
    let L := D ∩ {w | f w ≤ z}
    let R := D ∩ {w | z ≤ f w}
    let Q := D ∩ {w | f w = z}
    have gone : insert i s ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) := by
      intro h
      obtain ⟨_,w,⟨_,wl⟩,ww⟩ := (mem_hits U s).mp h
      exact (lt.trans (hi w (ww i (Finset.mem_insert_self _ _)))).not_ge wl
    have gone' : t ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
      intro h
      obtain ⟨_,w,⟨dw,wr⟩,ww⟩ := (mem_hits U s).mp h
      exact (lo w ⟨dw,mem_iInter₂.mpr ww⟩).not_ge wr
    have seen : insert i s ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j) := by
      refine (mem_hits U s).mpr ⟨Finset.subset_insert _ _,x,dx,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact xi
      · exact incl x (dp dx) j hj
    have lesser {W : Set E} (wd : W ⊆ D) {a} (da : a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j))
        (wa : a ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ W, ∀ j ∈ t, x ∈ U j)) : ((Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ W, ∀ j ∈ t, x ∈ U j)).card ≤ k := by
      have hlt := Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (mono_hits U s wd)).mpr ⟨a,da,wa⟩)
      omega
    have lm := lesser (W := L) inter_subset_left seen gone
    have rm := lesser (W := R) inter_subset_left ht gone'
    have ql : Q ⊆ L := fun _ h => ⟨h.1,le_of_eq h.2⟩
    have qm := le_trans (Finset.card_le_card (mono_hits U s ql)) lm
    have sl := ih L lm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_le f.continuous continuous_const))
      (dv.inter (convex_halfSpace_le f.toLinearMap.isLinear _))
    have sr := ih R rm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_le continuous_const f.continuous))
      (dv.inter (convex_halfSpace_ge f.toLinearMap.isLinear _))
    have sq := ih Q qm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_eq f.continuous continuous_const))
      (dv.inter (convex_hyperplane f.toLinearMap.isLinear _))
    have sp := splitSum U s (fun i => (g i).2) D dv f z
    rw [show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | f w = z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sq,
      show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | f w ≤ z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sl,
      show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | z ≤ f w}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sr,
      add_zero,add_zero] at sp
    exact sp
end Geometry

lemma mem_cofaces {C : Set (Finset (Fin n))} {s t : Finset (Fin n)} :
    t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) ↔ s ⊆ t ∧ ∃ a ∈ C, t ⊆ a := by
  classical
  simp

/-- A missing label forces the alternating sum on all its cofaces
(including the face itself, if present) to vanish. -/
theorem missing {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d)
    {s : Finset (Fin n)} (miss : s ∉ C) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), (-1 : ℤ)^t.card = 0 := by
  obtain ⟨U,hu,g⟩ := compactModel he h
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => miss (e ▸ he))
  let P := ⋂ j ∈ s, U j
  have pc : IsCompact P :=
    (g i).1.of_isClosed_subset (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1.isClosed)
      (fun _ hx => mem_iInter₂.mp hx i hi)
  have pv : Convex ℝ P := convex_iInter fun j => convex_iInter fun _ => (g j).2
  have cover (x) (hx : x ∈ P) : ∃ j ∉ s, x ∈ U j := by
    by_contra! out
    exact miss ((hu s).mpr ⟨x,fun j => ⟨fun h => Classical.byContradiction fun hj => out j hj h,
      fun h => mem_iInter₂.mp hx j h⟩⟩)
  have eq : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) := by
    ext t
    rw [mem_cofaces,mem_hits]
    constructor
    · rintro ⟨st,a,ha,ta⟩
      obtain ⟨x,hx⟩ := (hu a).mp ha
      exact ⟨st,x,mem_iInter₂.mpr fun j hj => (hx j).mpr (ta (st hj)),
        fun j hj => (hx j).mpr (ta hj)⟩
    · rintro ⟨st,x,_,hx⟩
      obtain ⟨a,ha⟩ := pattern U x
      exact ⟨st,a,(hu a).mpr ⟨x,ha⟩,fun j hj => (ha j).mp (hx _ hj)⟩
  rw [eq]
  exact coverSum U s (fun j => ⟨(g j).1.isClosed,(g j).2⟩) P pc pv
    (fun _ hx => mem_iInter₂.mp hx) cover

/-- A realizable subcode may lose cofaces, but any loss above a
missing label has zero total signed count. -/
theorem balance {C D : Set (Finset (Fin n))} (de : ∅ ∈ D) (dc : D ⊆ C)
    (h : RealizableIn C d) (r : RealizableIn D e)
    {s : Finset (Fin n)} (miss : s ∉ C) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) \ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a), (-1 : ℤ)^t.card = 0 := by
  have sub : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) := by
    intro t ht
    obtain ⟨st,a,ha,ta⟩ := mem_cofaces.mp ht
    exact mem_cofaces.mpr ⟨st,a,dc ha,ta⟩
  have eq := Finset.sum_sdiff (f := fun t => (-1 : ℤ)^t.card) sub
  rw [missing de r (show s ∉ D from fun hs => miss (dc hs)), add_zero,
    missing (dc de) h miss] at eq
  exact eq

/-- A nonempty collection of cofaces of a single parity cannot vanish. -/
theorem keep {C D : Set (Finset (Fin n))} (de : ∅ ∈ D) (dc : D ⊆ C)
    (h : RealizableIn C d) (r : RealizableIn D e)
    {s : Finset (Fin n)} (miss : s ∉ C) {k : ℕ}
    (uniform : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), t ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) → (-1 : ℤ)^t.card = (-1 : ℤ)^k) :
    (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) := by
  intro t ht
  by_contra lost
  let L := (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) \ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a)
  have pos : 0 < L.card :=
    Finset.card_pos.mpr ⟨t,Finset.mem_sdiff.mpr ⟨ht,lost⟩⟩
  have eq : ∑ u ∈ L, (-1 : ℤ)^u.card = L.card • ((-1 : ℤ)^k) :=
    Finset.sum_eq_card_nsmul fun u hu =>
      uniform u (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hu).2
  have zero : ∑ u ∈ L, (-1 : ℤ)^u.card = 0 := balance de dc h r miss
  rw [eq,nsmul_eq_mul] at zero
  exact (mul_ne_zero (by exact_mod_cast pos.ne') (pow_ne_zero k (by norm_num))) zero
end ClosedGrowth
end

section
/-! A witness rule that works across different sizes of maximal words. -/
open Set
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C : Set (Finset (Fin n))}

/-- Maximal words that have at least one forbidden subset. -/
def Critical (C : Set (Finset (Fin n))) (M : Finset (Fin n)) : Prop :=
  Maximal (· ∈ C) M ∧ ∃ s ⊆ M, s ∉ C

def Region (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (a : Finset (Fin n)) :=
  {x | ∀ i ∈ a, x ∈ U i}

/-- The restriction need only hit those one-letter deletions containing
the chosen missing word which belong to no other maximal word. -/
theorem retainMaxima (he : ∅ ∈ C)
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (hu : Codes C U)
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i))
    (S : Set (EuclideanSpace ℝ (Fin d))) (sc : IsCompact S) (sv : Convex ℝ S)
    (sn : S.Nonempty)
    (seed : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        (S ∩ Region U (M.erase i)).Nonempty) :
    ∀ M, Critical C M → (S ∩ Region U M).Nonempty := by
  let I := {M // Critical C M}
  let F (M : I) := Region U M.val
  have nz (M : I) : M.val.Nonempty := by
    obtain ⟨s,sm,miss⟩ := M.property.2
    exact (Finset.nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => miss (e ▸ he))).mono sm
  have cp (M : I) : IsCompact (F M) := by
    obtain ⟨i,hi⟩ := nz M
    refine (geo i).1.of_isClosed_subset ?_ (fun x hx => hx i hi)
    have eq : F M = ⋂ j ∈ M.val, U j := by ext; simp [F,Region]
    rw [eq]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => (geo j).1.isClosed
  have live (M : I) : (F M).Nonempty := by
    obtain ⟨x,hx⟩ := (hu _).mp M.property.1.1
    exact ⟨x,fun i hi => (hx i).mpr hi⟩
  have apart (M N : I) (ne : M ≠ N) : Disjoint (F M) (F N) := by
    apply disjoint_left.mpr
    intro x xm xn
    obtain ⟨w,hw⟩ := pattern U x
    have wc := (hu w).mpr ⟨x,hw⟩
    have mw : M.val ⊆ w := fun i hi => (hw i).mp (xm i hi)
    have nw : N.val ⊆ w := fun i hi => (hw i).mp (xn i hi)
    exact ne (Subtype.ext (Finset.Subset.antisymm
      (mw.trans (N.property.1.2 wc nw)) (nw.trans (M.property.1.2 wc mw))))
  intro A ha
  by_contra bad
  obtain ⟨K,sk,kc,kv,M,miss,others⟩ := lastMiss F cp live apart S sc sv sn
    ⟨⟨A,ha⟩,disjoint_left.mpr fun x xs xa => bad ⟨x,xs,xa⟩⟩
  obtain ⟨s,sm,absent,need⟩ := seed M.val M.property
  let V := fun i => K ∩ U i
  let B := {a : Finset (Fin n) | ∃ x, ∀ i, x ∈ V i ↔ i ∈ a}
  have real : RealizableIn B d :=
    ⟨V,fun _ => Iff.rfl,fun i => ⟨kc.isClosed.inter (geo i).1.isClosed,kv.inter (geo i).2⟩⟩
  have be : ∅ ∈ B := by
    obtain ⟨x,hx⟩ := (hu _).mp he
    exact ⟨x,fun i => ⟨fun hi => (hx i).mp hi.2,fun hi => (Finset.notMem_empty i hi).elim⟩⟩
  have sub : B ⊆ C := by
    rintro a ⟨x,hx⟩
    by_cases h : x ∈ K
    · exact (hu a).mpr ⟨x,fun i => ⟨fun hi => (hx i).mp ⟨h,hi⟩,
        fun hi => ((hx i).mpr hi).2⟩⟩
    · have e : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => h ((hx i).mpr hi).1
      rwa [e]
  have hit {t} (st : s ⊆ t) {x} (kx : x ∈ K) (xt : x ∈ Region U t) :
      t ∈ (Finset.univ.filter fun a : Finset (Fin n) => s ⊆ a ∧ ∃ b ∈ B, a ⊆ b) := by
    obtain ⟨w,hw⟩ := pattern V x
    exact mem_cofaces.mpr ⟨st,w,⟨x,hw⟩,fun i hi => (hw i).mp ⟨kx,xt i hi⟩⟩
  have recover := keep be sub (show RealizableIn C d from
    ⟨U,hu,fun i => ⟨(geo i).1.isClosed,(geo i).2⟩⟩) real absent (k := M.val.card)
  have uniform : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) =>
      s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), t ∉ (Finset.univ.filter fun t : Finset (Fin n) =>
      s ⊆ t ∧ ∃ a ∈ B, t ⊆ a) → (-1 : ℤ)^t.card = (-1 : ℤ)^M.val.card := by
    intro t ht lost
    obtain ⟨st,a,ac,ta⟩ := mem_cofaces.mp ht
    have only (N) (hn : Maximal (· ∈ C) N) (tn : t ⊆ N) : N = M.val := by
      let j : I := ⟨N,hn,s,st.trans tn,absent⟩
      by_contra ne
      obtain ⟨x,kx,xj⟩ := others j (fun e => ne (congrArg Subtype.val e))
      exact lost (hit st kx (fun i hi => xj i (tn hi)))
    obtain ⟨N,an,hn⟩ := (Set.toFinite C).exists_le_maximal ac
    have tm : t ⊆ M.val := (only N hn (ta.trans an)) ▸ (ta.trans an)
    have mt : M.val ⊆ t := by
      intro i hi
      by_contra it
      have te := Finset.subset_erase.mpr ⟨tm,it⟩
      obtain ⟨x,xs,xe⟩ := need i hi (fun h => it (st h))
        (fun L hl el => only L hl (te.trans el))
      exact lost (hit st (sk xs) (fun j hj => xe j (te hj)))
    rw [Finset.Subset.antisymm tm mt]
  obtain ⟨_,b,⟨x,hx⟩,mb⟩ := mem_cofaces.mp (recover uniform
    (mem_cofaces.mpr ⟨sm,M.val,M.property.1.1,Finset.Subset.refl _⟩))
  obtain ⟨i,hi⟩ := nz M
  exact disjoint_left.mp miss ((hx i).mpr (mb hi)).1 (fun j hj => ((hx j).mpr (mb hj)).2)

end ClosedGrowth
end

section
/-! A dimension bound from local Euler sums. Interpolation follows
PythonProgrammer77's R1.H1.R2, using the center and basis vectors.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R1.H1.R2.lean
-/
open Set Metric ContinuousLinearMap
open scoped Classical
namespace ClosedGrowth
variable {n d r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma interpolateFull (p : Fin (r + 1) → E) :
    ∃ F : (EuclideanSpace ℝ (Fin r)) →ᵃ[ℝ] E, ∀ j, ∃ v, ‖v‖ ≤ 1 ∧ F v = p j := by
  let b := p (Fin.last r)
  let L : (EuclideanSpace ℝ (Fin r)) →L[ℝ] E :=
    ∑ i : Fin r, (EuclideanSpace.proj i).smulRight (p i.castSucc - b)
  let e : Fin r → (EuclideanSpace ℝ (Fin r)) := fun i => EuclideanSpace.single i 1
  have he (i : Fin r) : ‖e i‖ = 1 := by simp [e]
  have hL (i : Fin r) : L (e i) = p i.castSucc - b := by
    unfold L
    rw [sum_apply]
    change (∑ j : Fin r, e i j • (p j.castSucc - b)) = _
    simp [e, ite_smul]
  refine ⟨L.toLinearMap.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) b, ?_⟩
  intro j
  induction j using Fin.lastCases with
  | last =>
    refine ⟨0,by simp,?_⟩
    change L 0 + b = _
    rw [map_zero,zero_add]
  | cast i =>
    refine ⟨e i, (he i).le, ?_⟩
    change L (e i) + b = _
    rw [hL, sub_add_cancel]

lemma interpolate {I : Type} [Fintype I]
    (hc : Fintype.card I ≤ r + 1) (p : I → E) :
    ∃ F : (EuclideanSpace ℝ (Fin r)) →ᵃ[ℝ] E, ∀ j, ∃ v, ‖v‖ ≤ 1 ∧ F v = p j := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (r + 1)) by simpa using hc)
  obtain ⟨F, hF⟩ := interpolateFull (r := r) (Function.extend f p (fun _ => 0))
  refine ⟨F, fun j => ?_⟩
  simpa only [f.injective.extend_apply] using hF (f j)

end


def Needs (a : Finset (Fin n)) (C : Set (Finset (Fin n))) : Prop :=
  ∃ s ⊆ a, s ∉ C

/-- The alternating sum over the faces containing a. -/
noncomputable def weight (C : Set (Finset (Fin n))) (a : Finset (Fin n)) : ℤ :=
  ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) =>
    a ⊆ t ∧ ∃ b ∈ C, t ⊆ b), (-1 : ℤ)^t.card

variable {C S : Set (Finset (Fin n))}

/-- A small sample retaining the maximal words with a forbidden subset. -/
theorem sample (he : ∅ ∈ C) (h : RealizableIn C d)
    (sub : S ⊆ C) (hr : 1 ≤ r) (size : Nat.card S ≤ r+1)
    (ridges : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        ∃ a ∈ S, M.erase i ⊆ a) :
    ∃ A, ∅ ∈ A ∧ S ⊆ A ∧ A ⊆ C ∧ (∀ M, Critical C M → M ∈ A) ∧ RealizableIn A r := by
  classical
  obtain ⟨U,hU,geo⟩ := compactModel he h
  choose p hp using fun a : S => (hU a.val).mp (sub a.property)
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨L,hl⟩ := interpolate (r := r) size p
  let E := EuclideanSpace ℝ (Fin r)
  let K := closedBall (0 : E) 1
  let V := fun i => K ∩ (L ⁻¹' U i)
  let A := {a : Finset (Fin n) | ∃ x, ∀ i, x ∈ V i ↔ i ∈ a}
  refine ⟨A,?_,?_,?_,?_,V,fun _ => Iff.rfl,fun i =>
    ⟨isClosed_closedBall.inter ((geo i).1.isClosed.preimage L.continuous_of_finiteDimensional),
     (convex_closedBall _ _).inter ((geo i).2.affine_preimage L)⟩⟩
  · let x : E := (2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have bad : x ∉ K := by
      simp [K,E,x,mem_closedBall,norm_smul]
    exact ⟨x,fun i => iff_of_false (fun h => bad h.1) (Finset.notMem_empty _)⟩
  · intro a ha
    obtain ⟨x,hx,hL⟩ := hl ⟨a,ha⟩
    have ok : x ∈ K := by simpa [K,mem_closedBall] using hx
    refine ⟨x,fun i => ?_⟩
    change (x ∈ K ∧ L x ∈ U i) ↔ _
    rw [and_iff_right ok,hL]
    exact hp ⟨a,ha⟩ i
  · rintro a ⟨x,hx⟩
    by_cases inside : x ∈ K
    · refine (hU a).mpr ⟨L x,fun i => ?_⟩
      exact (and_iff_right inside).symm.trans (hx i)
    · have eq : a = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i hi => inside ((hx i).mpr hi).1
      rwa [eq]

  · intro M hm
    have seed : ∀ N, Critical C N → ∃ s ⊆ N, s ∉ C ∧ ∀ i ∈ N, i ∉ s →
        (∀ T, Maximal (· ∈ C) T → N.erase i ⊆ T → T = N) →
          (L '' K ∩ Region U (N.erase i)).Nonempty := by
      intro N hn
      obtain ⟨s,hs,miss,touch⟩ := ridges N hn
      refine ⟨s,hs,miss,?_⟩
      intro i hi ni priv
      obtain ⟨a,ha,ea⟩ := touch i hi ni priv
      obtain ⟨x,hx,hL⟩ := hl ⟨a,ha⟩
      exact ⟨p ⟨a,ha⟩,⟨x,by simpa [K,mem_closedBall] using hx,hL⟩,
        fun j hj => (hp ⟨a,ha⟩ j).mpr (ea hj)⟩
    have comp := (isCompact_closedBall (0 : E) 1).image L.continuous_of_finiteDimensional
    have cv := (convex_closedBall (0 : E) (1 : ℝ)).affine_image L
    obtain ⟨_,⟨x,hx,rfl⟩,xm⟩ := retainMaxima he U hU geo (L '' K) comp cv
      ⟨L 0,0,by simp [K],rfl⟩ seed M hm
    obtain ⟨w,hw⟩ := pattern U (L x)
    have mw : M ⊆ w := fun j hj => (hw j).mp (xm j hj)
    have eq := Finset.Subset.antisymm mw (hm.1.2 ((hU _).mpr ⟨_,hw⟩) mw)
    rw [eq]
    exact ⟨x,fun j => (and_iff_right hx).trans (hw j)⟩

/-- A word absent from the sample but with a forbidden subset must have
zero weight, since all of its cofaces survive in the sample. -/
theorem sampleCore (he : ∅ ∈ C) (h : RealizableIn C d)
    (sub : S ⊆ C) (hr : 1 ≤ r) (size : Nat.card S ≤ r+1)
    (zeros : ∀ a ∈ C, Needs a C → weight C a = 0 → a ∈ S)
    (ridges : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        ∃ a ∈ S, M.erase i ⊆ a) :
    ∃ A, ∅ ∈ A ∧ S ⊆ A ∧ A ⊆ C ∧ RealizableIn A r ∧
      ∀ a ∈ C, a ∉ A → ∀ b ⊆ a, b ∈ C := by
  obtain ⟨A,ae,sa,ac,retain,ar⟩ := sample he h sub hr size ridges
  refine ⟨A,ae,sa,ac,ar,?_⟩
  intro a ha lost s ss
  by_contra miss
  have eq : (Finset.univ.filter fun t : Finset (Fin n) => a ⊆ t ∧ ∃ b ∈ C, t ⊆ b) =
      (Finset.univ.filter fun t : Finset (Fin n) => a ⊆ t ∧ ∃ b ∈ A, t ⊆ b) := by
    ext t
    rw [mem_cofaces,mem_cofaces]
    constructor
    · rintro ⟨at',b,hb,tb⟩
      obtain ⟨M,bm,hm⟩ := (Set.toFinite C).exists_le_maximal hb
      have tm : t ⊆ M := tb.trans bm
      exact ⟨at',M,retain M ⟨hm,s,ss.trans (at'.trans tm),miss⟩,tm⟩
    · rintro ⟨at',b,hb,tb⟩
      exact ⟨at',b,ac hb,tb⟩
  apply lost
  apply sa
  apply zeros a ha ⟨s,ss,miss⟩
  unfold weight
  rw [eq]
  exact missing ae ar lost

/-- A general dimension bound using only a sample and the neurons
occurring in the remaining downward-closed part of the code. -/
theorem sampleBound {p : ℕ} (he : ∅ ∈ C) (nf : Finset.univ ∉ C) (h : RealizableIn C d)
    (sub : S ⊆ C) (hr : 1 ≤ r) (size : Nat.card S ≤ r+1)
    (zeros : ∀ a ∈ C, Needs a C → weight C a = 0 → a ∈ S)
    (ridges : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        ∃ a ∈ S, M.erase i ⊆ a)
    (e : Fin (p+1) ↪ Fin n)
    (supp : ∀ a ∈ C, a ∉ S → (∀ b ⊆ a, b ∈ C) →
      (∀ i ∈ a, i ∈ range e) ∧ ∃ j, e j ∉ a) :
    RealizableIn C (r+p) := by
  obtain ⟨A,ae,sa,ac,ar,free⟩ := sampleCore he h sub hr size zeros ridges
  -- Keep the chosen words in the restriction for the support test.
  exact addSupported ae nf ac ar free e (fun a ha na => supp a ha (fun sa' => na (sa sa')) (free a ha na))

end ClosedGrowth
end

section
/-! Strict upper bounds when a common letter occurs in an obstruction
at every critical maximum and selected letters can protect the local cuts. -/
open Set
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C : Set (Finset (Fin (n+1)))}

def width (n : ℕ) := n.choose (n/2)

lemma widthGap (hn : 6 ≤ n) : width (n-1) + n + 2 < width n := by
  obtain _ | m := n
  · omega
  simp only [Nat.add_sub_cancel,width]
  apply lt_of_lt_of_le _ (Nat.choose_le_middle (m/2+1) (m+1))
  rw [Nat.choose_succ_succ',← Nat.choose_symm (show m/2+1 ≤ m by omega)]
  have rising (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ m/2) : m.choose 2 ≤ m.choose k := by
    induction lo with
    | refl => exact le_rfl
    | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hi)
  have l := rising (m-(m/2+1)) (by omega) (by omega)
  rw [Nat.choose_two_right] at l
  have big : 2 * (m+4) ≤ m * (m-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ m by omega)
    rw [show 5+k-1 = 4+k by omega]
    nlinarith
  omega

/-- Sample the maxima with a private deletion outside a shared set.
Every other critical maximum is retained by the sweep argument. -/
theorem coreSample {r : ℕ} (he : ∅ ∈ C) (h : RealizableIn C d)
    (c : Finset (Fin (n+1))) (shared : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ c ⊆ s) :
    ∀ (T : Set (Finset (Fin (n+1)))), T ⊆ C → 1 ≤ r → Nat.card T + width (n-c.card) ≤ r+1 →
    ∃ A, ∅ ∈ A ∧ T ⊆ A ∧ A ⊆ C ∧ (∀ M, Critical C M → M ∈ A) ∧ RealizableIn A r := by
  intro T tc hr budget
  classical
  let S := {M | Critical C M ∧ ∃ i ∈ M, c ⊆ M.erase i ∧
    ∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M}
  have sub : S ⊆ C := fun _ hM => hM.1.1.1
  have count := tagCount (Set.toFinite S).toFinset c (by
    intro M hm
    have sm : M ∈ S := (Set.toFinite S).mem_toFinset.mp hm
    obtain ⟨i,hi,ci,priv⟩ := sm.2
    refine ⟨i,hi,ci,?_⟩
    intro N hn
    have sn : N ∈ S := (Set.toFinite S).mem_toFinset.mp hn
    exact priv N sn.1.1)
  have size : Nat.card S ≤ width (n-c.card) := by
    rw [Nat.card_eq_fintype_card,← (Set.toFinite S).card_toFinset]
    rw [Fintype.card_fin,show n+1-c.card-1 = n-c.card by omega] at count
    exact count
  have joint : Nat.card (T ∪ S : Set (Finset (Fin (n+1)))) ≤ r+1 := by
    exact (Set.ncard_union_le T S).trans ((Nat.add_le_add_left size _).trans budget)
  have cond : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        ∃ a ∈ T ∪ S, M.erase i ⊆ a := by
    intro M hm
    obtain ⟨s,sm,miss,cs⟩ := shared M hm
    refine ⟨s,sm,miss,?_⟩
    intro i hi ni priv
    have ci : c ⊆ M.erase i := Finset.subset_erase.mpr ⟨cs.trans sm,fun ic => ni (cs ic)⟩
    exact ⟨M,Or.inr ⟨hm,i,hi,ci,priv⟩,Finset.erase_subset _ _⟩
  obtain ⟨A,ae,ta,ac,keep,ar⟩ := sample he h (union_subset tc sub) hr joint cond
  exact ⟨A,ae,fun _ ht => ta (Or.inl ht),ac,keep,ar⟩

theorem protectedSample {r : ℕ} (hr : 1 ≤ r) (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (h : RealizableIn C d) (c : Finset (Fin (n+1)))
    (shared : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ c ⊆ s)
    (J : Finset (Fin (n+1))) (ad : Addable C J)
    {T : Set (Finset (Fin (n+1)))} (tc : T ⊆ C)
    (budget : Nat.card T + width (n-c.card) ≤ r+1)
    (guarded : ∀ a ∈ C, a ∉ T → Needs a C → ∀ t ⊆ a, a ∩ J ⊆ t → t ∈ C) :
    RealizableIn C (r+n+2) := by
  obtain ⟨A,ae,ta,ac,keep,ar⟩ := coreSample he h c shared T tc hr budget
  let B := {a ∈ C | a ∈ A ∨ ¬ Needs a C}
  have ab : A ⊆ B := fun _ ha => ⟨ac ha,Or.inl ha⟩
  have bc : B ⊆ C := fun _ ha => ha.1
  have br : RealizableIn B (r+n) := by
    apply addSupported ae (fun h => nf (bc h)) ab ar _ (Function.Embedding.refl _)
    · intro a ha _
      refine ⟨fun i _ => ⟨i,rfl⟩,?_⟩
      by_contra! bad
      exact nf ((Finset.eq_univ_of_forall bad) ▸ bc ha)
    · intro a ha na b ba
      have free := ha.2.resolve_left na
      exact ⟨Classical.byContradiction fun miss => free ⟨b,ba,miss⟩,
        Or.inr fun ⟨s,ss,miss⟩ => free ⟨s,ss.trans ba,miss⟩⟩
  apply interiorRestore (ab ae) bc br J ad
  intro a ha
  by_cases at₀ : a ∈ T
  · exact ⟨a,ab (ta at₀),Finset.Subset.refl _,fun _ ht ha _ => by rwa [Finset.inter_eq_left.mpr ha]⟩
  by_cases need : Needs a C
  · obtain ⟨M,am,hm⟩ := (Set.toFinite C).exists_le_maximal ha
    obtain ⟨s,sa,miss⟩ := need
    refine ⟨M,ab (keep M ⟨hm,s,sa.trans am,miss⟩),am,?_⟩
    intro t _ _ cover
    apply guarded a ha at₀ ⟨s,sa,miss⟩ _ Finset.inter_subset_right
    intro i hi
    obtain ⟨ia,ij⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨cover (Finset.mem_inter.mpr ⟨am ia,ij⟩),ia⟩
  · exact ⟨a,⟨ha,Or.inr need⟩,Finset.Subset.refl _,fun _ ht ta _ =>
      by rwa [Finset.inter_eq_left.mpr ta]⟩

theorem protectedBound (hn : 6 ≤ n) (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (h : RealizableIn C d) (c : Fin (n+1))
    (shared : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ c ∈ s)
    (J : Finset (Fin (n+1))) (ad : Addable C J)
    (guarded : ∀ a ∈ C, Needs a C → ∀ t ⊆ a, a ∩ J ⊆ t → t ∈ C) :
    ∃ k < width n, RealizableIn C k := by
  refine ⟨_,widthGap hn,protectedSample (Nat.choose_pos (Nat.div_le_self _ _)) he nf h
    {c} ?_ J ad (T := ∅) (empty_subset _) ?_ (fun a ha _ => guarded a ha)⟩
  · intro M hm
    obtain ⟨s,sm,miss,cs⟩ := shared M hm
    exact ⟨s,sm,miss,Finset.singleton_subset_iff.mpr cs⟩
  · simp

theorem oneHole (hn : 6 ≤ n ∨ n = 5) (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (h : RealizableIn C d) (s : Finset (Fin (n+1))) (miss : s ∉ C)
    (only : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C → t = s)
    (small : n = 5 → 2 ≤ s.card) :
    ∃ k < width n, RealizableIn C k := by
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    (show s ≠ ∅ from fun e => miss (e ▸ he)))
  have room : ∃ r, 1 ≤ r ∧ width (n-s.card) ≤ r+1 ∧ r+n+2 < width n := by
    rcases hn with big | eq
    · refine ⟨width (n-1),Nat.choose_pos (Nat.div_le_self _ _),?_,widthGap big⟩
      exact Nat.le_succ_of_le ((Nat.choose_le_choose _ (show n-s.card ≤ n-1 by omega)).trans
        (Nat.choose_le_middle _ _))
    · have lo := small eq
      refine ⟨2,by decide,?_,by rw [eq]; decide⟩
      exact (Nat.choose_le_choose _ (show n-s.card ≤ 3 by omega)).trans
        ((Nat.choose_le_middle _ _).trans (by decide))
  obtain ⟨r,hr,room,gap⟩ := room
  have shared : ∀ M, Critical C M → ∃ t ⊆ M, t ∉ C ∧ s ⊆ t := by
    intro M hm
    obtain ⟨t,tm,no⟩ := hm.2
    exact ⟨t,tm,no,(only M hm.1.1 t tm no).symm.le⟩
  refine ⟨_,gap,protectedSample hr he nf h s shared sᶜ ?_ (T := ∅) (empty_subset _)
    (by simpa using room) ?_⟩
  · intro a ha b ab bj face
    obtain ⟨u,hu,bu⟩ := face
    by_contra bad
    have bs := only u hu b bu bad
    subst b
    apply miss
    have sa : s ⊆ a := by
      intro i hi
      exact (Finset.mem_union.mp (bj hi)).resolve_right (fun no => Finset.mem_compl.mp no hi)
    rwa [Finset.Subset.antisymm sa ab]
  · intro a ha _ need t ta at'
    by_contra bad
    have ts := only a ha t ta bad
    subst t
    apply miss
    have as' : a ⊆ s := by
      intro i hi
      by_contra no
      exact no (at' (Finset.mem_inter.mpr ⟨hi,Finset.mem_compl.mpr no⟩))
    rwa [Finset.Subset.antisymm ta as']


/-- Missing faces restricted to an interval of the Boolean lattice.
No assumption on which of the intermediate faces occur as words. -/
theorem intervalBound {r : ℕ} (hr : 1 ≤ r) (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (h : RealizableIn C d) (c D : Finset (Fin (n+1)))
    (loc : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C → c ⊆ t ∧ t ⊆ D)
    (budget : 2 ^ (D \ c).card + width (n-c.card) ≤ r+1) :
    RealizableIn C (r+n+2) := by
  classical
  let T := {a ∈ C | c ⊆ a ∧ a ⊆ D}
  have size : Nat.card T ≤ 2 ^ (D \ c).card := by
    let f : T → ↥((D \ c).powerset) :=
      fun a => ⟨a.val \ c,Finset.mem_powerset.mpr (fun i hi =>
        Finset.mem_sdiff.mpr ⟨a.property.2.2 (Finset.mem_sdiff.mp hi).1,
          (Finset.mem_sdiff.mp hi).2⟩)⟩
    have inj : Function.Injective f := by
      intro a b eq
      have same : a.val \ c = b.val \ c := congrArg Subtype.val eq
      apply Subtype.ext
      rw [← Finset.sdiff_union_of_subset a.property.2.1,same,
        Finset.sdiff_union_of_subset b.property.2.1]
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powerset]
      using Nat.card_le_card_of_injective f inj
  have shared : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ c ⊆ s := by
    intro M hm
    obtain ⟨s,sm,miss⟩ := hm.2
    exact ⟨s,sm,miss,(loc M hm.1.1 s sm miss).1⟩
  apply protectedSample hr he nf h c shared Dᶜ _ (T := T) (fun _ h => h.1)
    ((Nat.add_le_add_right size _).trans budget)
  · intro a ha out need t ta cover
    by_contra no
    obtain ⟨ct,td⟩ := loc a ha t ta no
    apply out
    refine ⟨ha,ct.trans ta,?_⟩
    intro i hi
    by_contra bad
    exact bad (td (cover (Finset.mem_inter.mpr ⟨hi,Finset.mem_compl.mpr bad⟩)))
  · intro a ha b ab bj face
    obtain ⟨u,hu,bu⟩ := face
    by_contra no
    have bd := (loc u hu b bu no).2
    have ba : b ⊆ a := fun i hi => (Finset.mem_union.mp (bj hi)).resolve_right
      (fun out => Finset.mem_compl.mp out (bd hi))
    exact no ((Finset.Subset.antisymm ab ba) ▸ ha)

end ClosedGrowth
end

section
open Set
open scoped Classical
namespace ClosedGrowth

theorem singletonSix {C : Set (Finset (Fin 6))} {d : ℕ}
    (he : ∅ ∈ C) (nf : Finset.univ ∉ C) (h : RealizableIn C d)
    (c : Fin 6) (miss : {c} ∉ C)
    (hole : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C → t = {c}) :
    ∃ k < width 5, RealizableIn C k := by
  classical
  have shared : ∀ M, Critical C M → ∃ t ⊆ M, t ∉ C ∧ ({c} : Finset (Fin 6)) ⊆ t := by
    intro M hm
    obtain ⟨t,tm,no⟩ := hm.2
    exact ⟨t,tm,no,(hole M hm.1.1 t tm no).symm.le⟩
  let P := (Finset.univ : Finset (Fin 6)).erase c
  by_cases full : P ∈ C
  · obtain ⟨A,ae,pa,ac,keep,ar⟩ := coreSample (n := 5) (r := 6) he h {c} shared {P}
      (singleton_subset_iff.mpr full) (by decide) (by simp [width]; decide)
    have ad : Addable C P := by
      intro a ha b ab bj face
      obtain ⟨u,hu,bu⟩ := face
      by_contra no
      have eq := hole u hu b bu no
      have ca := (Finset.mem_union.mp (bj (show c ∈ b by rw [eq]; simp))).resolve_right
        (Finset.notMem_erase c _)
      have ba : b ⊆ a := by rw [eq]; exact Finset.singleton_subset_iff.mpr ca
      exact no ((Finset.Subset.antisymm ab ba) ▸ ha)
    refine ⟨8,by decide,interiorRestore ae ac ar P ad ?_⟩
    intro a ha
    by_cases ca : c ∈ a
    · obtain ⟨M,am,hm⟩ := (Set.toFinite C).exists_le_maximal ha
      have ma := keep M ⟨hm,{c},Finset.singleton_subset_iff.mpr (am ca),miss⟩
      refine ⟨M,ma,am,?_⟩
      intro t ht ta cover
      by_contra no
      have eq := hole a ha (t ∩ a) Finset.inter_subset_right no
      apply miss
      have ac' : a ⊆ {c} := by
        intro i hi
        by_cases ic : i = c
        · exact Finset.mem_singleton.mpr ic
        rw [← eq]
        exact Finset.mem_inter.mpr ⟨cover (Finset.mem_inter.mpr
          ⟨am hi,Finset.mem_erase.mpr ⟨ic,Finset.mem_univ _⟩⟩),hi⟩
      rwa [← Finset.Subset.antisymm ac' (Finset.singleton_subset_iff.mpr ca)]
    · refine ⟨P,pa (mem_singleton _),Finset.subset_erase.mpr ⟨Finset.subset_univ _,ca⟩,?_⟩
      intro t _ _ _
      by_contra no
      have eq := hole a ha (t ∩ a) Finset.inter_subset_right no
      exact ca (Finset.mem_inter.mp (show c ∈ t ∩ a by rw [eq]; simp)).2
  · obtain ⟨A,ae,_,ac,keep,ar⟩ := coreSample (n := 5) (r := 5) he h {c} shared ∅
      (empty_subset _) (by decide) (by simp [width]; decide)
    refine ⟨9,by decide,markerBound (r := 4) c ae ac ar nf miss hole full ?_⟩
    intro a ha ca
    obtain ⟨M,am,hm⟩ := (Set.toFinite C).exists_le_maximal ha
    exact ⟨M,keep M ⟨hm,{c},Finset.singleton_subset_iff.mpr (am ca),miss⟩,am⟩

theorem singleMissingFace {n d : ℕ} {C : Set (Finset (Fin (n+1)))}
    (hn : 5 ≤ n) (he : ∅ ∈ C) (nf : Finset.univ ∉ C) (h : RealizableIn C d)
    (s : Finset (Fin (n+1))) (miss : s ∉ C)
    (hole : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C → t = s) :
    ∃ k < width n, RealizableIn C k := by
  rcases hn.eq_or_lt with rfl | big
  · by_cases large : 2 ≤ s.card
    · exact oneHole (Or.inr rfl) he nf h s miss hole (fun _ => large)
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (show s ≠ ∅ from fun e => miss (e ▸ he)))
    obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    exact singletonSix he nf h c miss hole
  exact oneHole (Or.inl big) he nf h s miss hole (by omega)

end ClosedGrowth
end

theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H3_R1.H1 := by
  intro n hn C he nf s miss hole d real
  obtain _ | m := n
  · omega
  exact ClosedGrowth.singleMissingFace (n := m) (by omega) he nf real s miss hole
