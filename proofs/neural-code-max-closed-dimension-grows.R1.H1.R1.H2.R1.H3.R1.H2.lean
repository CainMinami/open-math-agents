import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1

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
/-! A bound computed directly from the code. -/
open Set
open scoped Classical
namespace ClosedGrowth
variable {n d r p : ℕ} {C : Set (Finset (Fin n))}

def Private (C : Set (Finset (Fin n))) (M : Finset (Fin n)) (i : Fin n) :=
  ∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M

lemma privateWeight {M : Finset (Fin n)} (hm : Maximal (· ∈ C) M)
    {i : Fin n} (hi : i ∈ M) (only : Private C M i) : weight C (M.erase i) = 0 := by
  have eq : (Finset.univ.filter fun t : Finset (Fin n) =>
      M.erase i ⊆ t ∧ ∃ b ∈ C, t ⊆ b) = {M.erase i,M} := by
    ext t
    rw [mem_cofaces, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨et,b,hb,tb⟩
      obtain ⟨N,bn,hn⟩ := (Set.toFinite C).exists_le_maximal hb
      have tn : t ⊆ N := tb.trans bn
      rw [only N hn (et.trans tn)] at tn
      by_cases it : i ∈ t
      · right
        exact Finset.Subset.antisymm tn (by
          simpa [Finset.insert_erase hi] using Finset.insert_subset it et)
      · exact Or.inl (Finset.Subset.antisymm (Finset.subset_erase.mpr ⟨tn,it⟩) et)
    · rintro (rfl | rfl)
      · exact ⟨Finset.Subset.refl _,M,hm.1,Finset.erase_subset _ _⟩
      · exact ⟨Finset.erase_subset _ _,_,hm.1,Finset.Subset.refl _⟩
  have ne : M.erase i ≠ M := fun e => Finset.notMem_erase i M (e.symm ▸ hi)
  have num : M.card = (M.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  unfold weight
  rw [eq,Finset.sum_pair ne,num,pow_succ]
  simp

/-- A maximal word needs its own witness only when every forbidden subset
can be extended to a forbidden deletion that belongs to no other maximum. -/
def Charged (C : Set (Finset (Fin n))) (M : Finset (Fin n)) :=
  Critical C M ∧ ∀ s ⊆ M, s ∉ C → ∃ i ∈ M, i ∉ s ∧ Private C M i ∧ M.erase i ∉ C

def Seeds (C : Set (Finset (Fin n))) :=
  {a ∈ C | (Needs a C ∧ weight C a = 0) ∨ Charged C a}

theorem seedBound (he : ∅ ∈ C) (nf : Finset.univ ∉ C) (h : RealizableIn C d)
    (hr : 1 ≤ r) (size : Nat.card (Seeds C) ≤ r+1)
    (e : Fin (p+1) ↪ Fin n)
    (supp : ∀ a ∈ C, (∀ b ⊆ a, b ∈ C) →
      (∀ i ∈ a, i ∈ range e) ∧ ∃ j, e j ∉ a) :
    RealizableIn C (r+p) := by
  apply sampleBound he nf h (S := Seeds C) (fun _ ha => ha.1) hr size
    (fun _ ha need zero => ⟨ha,Or.inl ⟨need,zero⟩⟩) _ e (fun a ha _ => supp a ha)
  intro M hm
  by_cases charge : Charged C M
  · obtain ⟨s,sm,miss⟩ := hm.2
    exact ⟨s,sm,miss,fun i _ _ _ => ⟨M,⟨hm.1.1,Or.inr charge⟩,Finset.erase_subset i M⟩⟩
  unfold Charged at charge
  rw [and_iff_right hm] at charge
  push Not at charge
  obtain ⟨s,sm,miss,ok⟩ := charge
  refine ⟨s,sm,miss,?_⟩
  intro i hi ni only
  have a : M.erase i ∈ C := ok i hi ni only
  exact ⟨M.erase i,⟨a,Or.inl ⟨⟨s,Finset.subset_erase.mpr ⟨sm,ni⟩,miss⟩,
    privateWeight hm.1 hi only⟩⟩,Finset.Subset.refl _⟩

theorem fullSeedBound {C : Set (Finset (Fin (n+1)))} (he : ∅ ∈ C)
    (nf : Finset.univ ∉ C) (h : RealizableIn C d)
    (hr : 1 ≤ r) (size : Nat.card (Seeds C) ≤ r+1) :
    RealizableIn C (r+n) := by
  apply seedBound he nf h hr size (Function.Embedding.refl _)
  intro a ha _
  refine ⟨fun i _ => ⟨i,rfl⟩,?_⟩
  by_contra! bad
  exact nf ((Finset.eq_univ_of_forall bad) ▸ ha)

end ClosedGrowth
end

section
/-! Charge a required witness to a pair when no four neurons fire together. -/
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C : Set (Finset (Fin n))}

lemma needsTwo (he : ∅ ∈ C) {a} (ha : a ∈ C) (need : Needs a C) : 2 ≤ a.card := by
  obtain ⟨s,sa,miss⟩ := need
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    (show s ≠ ∅ from fun e => miss (e ▸ he)))
  have lt := Finset.card_lt_card (show s ⊂ a from
    ⟨sa,fun e => miss ((Finset.Subset.antisymm e sa) ▸ ha)⟩)
  omega

lemma maximalWeight {M} (hm : Maximal (· ∈ C) M) : weight C M ≠ 0 := by
  have eq : (Finset.univ.filter fun t : Finset (Fin n) =>
      M ⊆ t ∧ ∃ b ∈ C, t ⊆ b) = {M} := by
    ext t
    rw [mem_cofaces,Finset.mem_singleton]
    constructor
    · rintro ⟨mt,b,hb,tb⟩
      exact Finset.Subset.antisymm (tb.trans (hm.2 hb (mt.trans tb))) mt
    · rintro rfl
      exact ⟨Finset.Subset.refl _,_,hm.1,Finset.Subset.refl _⟩
  unfold weight
  rw [eq,Finset.sum_singleton]
  exact pow_ne_zero _ (by decide)

/-- A seed is either a present lower face, or has an absent private
ridge. A seed of size two always uses its own pair. -/
theorem seedInjection (he : ∅ ∈ C) (k : ℕ) (hk : 3 ≤ k)
    (top : ∀ a ∈ C, a.card ≤ k) :
    ∃ f : Seeds C → Finset (Fin n), Function.Injective f ∧
      ∀ a, 2 ≤ (f a).card ∧ (f a).card < k ∧ f a ⊆ a.val ∧ Needs (f a) C := by
  classical
  have chooseFace (a : Seeds C) : ∃ t : Finset (Fin n),
      (2 ≤ t.card ∧ t.card < k ∧ t ⊆ a.val ∧ Needs t C) ∧
      (t = a.val ∨ (t ∉ C ∧ ∀ N, Maximal (· ∈ C) N → t ⊆ N → N = a.val)) := by
    obtain ⟨ha,cond⟩ := a.property
    have need : Needs a.val C := cond.elim And.left (fun h => h.1.2)
    by_cases lt : a.val.card < k
    · exact ⟨a.val,⟨needsTwo he ha need,lt,Finset.Subset.refl _,need⟩,Or.inl rfl⟩
    have hm : Maximal (· ∈ C) a.val := ⟨ha,fun b hb ab =>
      (Finset.eq_of_subset_of_card_le ab ((top b hb).trans (le_of_not_gt lt))).ge⟩
    have charge := cond.resolve_left fun x => maximalWeight hm x.2
    obtain ⟨s,sa,no⟩ := need
    obtain ⟨i,hi,_,only,lost⟩ := charge.2 s sa no
    have := Finset.card_erase_add_one hi
    have := top _ ha
    exact ⟨a.val.erase i,⟨by omega,by omega,Finset.erase_subset _ _,
      _,Finset.Subset.refl _,lost⟩,Or.inr ⟨lost,only⟩⟩
  choose f hf rule using chooseFace
  refine ⟨f,?_,hf⟩
  have recover (a : Seeds C) (t : Finset (Fin n)) (e : f a = t) :
      (t ∈ C → a.val = t) ∧ (t ∉ C → ∀ N, Maximal (· ∈ C) N → t ⊆ N → a.val = N) := by
    subst t
    rcases rule a with eq | ⟨lost,only⟩
    · exact ⟨fun _ => eq.symm,fun no => (no (eq.symm ▸ a.property.1)).elim⟩
    exact ⟨fun yes => (lost yes).elim,fun _ N hn tn => (only N hn tn).symm⟩
  intro a b eq
  apply Subtype.ext
  have ra := recover a (f b) eq
  have rb := recover b (f b) rfl
  by_cases yes : f b ∈ C
  · exact (ra.1 yes).trans (rb.1 yes).symm
  obtain ⟨M,bm,hm⟩ := (Set.toFinite C).exists_le_maximal b.property.1
  have tm := (hf b).2.2.1.trans bm
  exact (ra.2 yes M hm tm).trans (rb.2 yes M hm tm).symm

theorem pairBudget (he : ∅ ∈ C) (top : ∀ a ∈ C, a.card ≤ 3) :
    Nat.card (Seeds C) ≤ n.choose 2 := by
  obtain ⟨f,inj,hf⟩ := seedInjection he 3 le_rfl top
  let P := Finset.powersetCard 2 (Finset.univ : Finset (Fin n))
  have mem (a) : f a ∈ P := Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,by have h := hf a; omega⟩
  have h := Fintype.card_le_of_injective (fun a => (⟨f a,mem a⟩ : P))
    (fun _ _ e => inj (congrArg Subtype.val e))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,P,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin] using h

lemma threeRoom (m : ℕ) (hm : 7 ≤ m) :
    (m+1).choose 2 + m ≤ m.choose (m/2) := by
  apply le_trans _ (Nat.choose_le_middle 3 _)
  induction hm with
  | refl => decide
  | @step m hm ih =>
    have ample : (m+1).choose 1 + 1 ≤ m.choose 2 := by
      rw [Nat.choose_one_right,Nat.choose_two_right]
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show 7+l-1 = 6+l by omega]
      have : 2 * (7+l+1+1) ≤ (7+l)*(6+l) := by nlinarith
      omega
    rw [Nat.choose_succ_succ (m+1) 1,Nat.choose_succ_succ m 2]
    change (m+1).choose 1 + (m+1).choose 2 + (m+1) ≤ m.choose 2 + m.choose 3
    omega

theorem threeSparse (hn : 8 ≤ n) (he : ∅ ∈ C) (h : RealizableIn C d)
    (top : ∀ a ∈ C, a.card ≤ 3) :
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k := by
  obtain _ | m := n
  · omega
  have big := threeRoom m (by omega)
  have nf : Finset.univ ∉ C := by
    intro bad
    have x := top _ bad
    rw [Finset.card_univ,Fintype.card_fin] at x
    omega
  let r := (m+1).choose 2 - 1
  have pos : 2 ≤ (m+1).choose 2 := by
    exact le_trans (by decide : 2 ≤ Nat.choose 3 2) (Nat.choose_le_choose 2 (by omega))
  refine ⟨r+m,by simp only [Nat.add_sub_cancel]; unfold r; omega,?_⟩
  exact fullSeedBound he nf h (by unfold r; omega)
    ((pairBudget he top).trans (by unfold r; omega))

end ClosedGrowth
end

section
/-! An initial segment of the Boolean lattice fits below the central
level on one fewer letter once the rank is at most (n+1)/3. -/
open Finset
namespace ClosedGrowth

lemma lowerLevels (n k : ℕ) (room : 3*k ≤ n+1) :
    (k+2) * (∑ j ∈ range k, n.choose j) ≤ (2*k+1) * n.choose (k-1) := by
  cases k with
  | zero => simp
  | succ a =>
    have step (j) (hj : j ∈ range a) :
        (2*(a+1)+1) * n.choose j ≤ a * n.choose (j+1) := by
      have := mem_range.mp hj
      calc
        _ ≤ (n-j) * n.choose j := Nat.mul_le_mul_right _ (by omega)
        _ = (j+1) * n.choose (j+1) := by
          rw [mul_comm,← Nat.choose_succ_right_eq,mul_comm]
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have h := sum_le_sum step
    rw [← mul_sum,← mul_sum] at h
    have e := sum_range_succ' (fun j => n.choose j) a
    have bound := h.trans (Nat.mul_le_mul_left a
      (show (∑ j ∈ range a, n.choose (j+1)) ≤ ∑ j ∈ range (a+1), n.choose j by
        rw [e]; exact Nat.le_add_right _ _))
    rw [sum_range_succ] at bound
    rw [sum_range_succ,Nat.add_sub_cancel]
    nlinarith

lemma levelRatio (m a : ℕ) (ha : 3 ≤ a) (hm : 3*a+1 ≤ m) :
    (2*(a+1)+1) * ((m+1)*(a+1)*(a+2)) ≤
      (a+1+2) * ((m+1-a)*(m-a)*(m-(a+1))) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [show 3*(3+x)+1+b+1-(3+x) = 2*x+8+b by omega,
    show 3*(3+x)+1+b-(3+x) = 2*x+7+b by omega,
    show 3*(3+x)+1+b-(3+x+1) = 2*x+6+b by omega]
  linarith [show 0 ≤ 36 + 217*x + 136*x^2 + 29*x^3 + 2*x^4 +
    b*(10*x^3+129*x^2+529*x+696) + b^2*(x+6)*(6*x+21) + b^3*(x+6) from Nat.zero_le _]

theorem lowerRoom (m k : ℕ) (hk : 4 ≤ k) (room : 3*k ≤ m+2) :
    (∑ j ∈ range k, (m+1).choose j) ≤ m.choose (m/2) := by
  obtain _ | a := k
  · omega
  apply le_trans _ (Nat.choose_le_middle (a+2) m)
  have geo := lowerLevels (m+1) (a+1) room
  rw [Nat.add_sub_cancel] at geo
  have rat := levelRatio m a (by omega) (by omega)
  let p := (m+1)*(a+1)*(a+2)
  have eq : (m+1).choose a * ((m+1-a)*(m-a)*(m-(a+1))) = m.choose (a+2) * p := by
    unfold p
    calc
      _ = (m.choose a * (m+1)) * (m-a) * (m-(a+1)) := by
        rw [Nat.choose_mul_succ_eq m a]; ring
      _ = (m.choose a * (m-a)) * (m-(a+1)) * (m+1) := by ring
      _ = (m.choose (a+1) * (m-(a+1))) * (a+1) * (m+1) := by
        rw [← Nat.choose_succ_right_eq m a]; ring
      _ = _ := by rw [← Nat.choose_succ_right_eq m (a+1)]; ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (a+1+2)*p by unfold p; positivity)
  calc
    _ = (a+1+2) * (∑ j ∈ range (a+1), (m+1).choose j) * p := by ring
    _ ≤ _ := Nat.mul_le_mul_right p geo
    _ = (m+1).choose a * ((2*(a+1)+1)*p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ rat
    _ = (a+1+2) * ((m+1).choose a * ((m+1-a)*(m-a)*(m-(a+1)))) := by ring
    _ = _ := by rw [eq]; ring

end ClosedGrowth
end

section
open Finset
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C : Set (Finset (Fin n))}

lemma levelBudget (he : ∅ ∈ C) (k : ℕ) (hk : 3 ≤ k)
    (top : ∀ a ∈ C, a.card ≤ k) :
    Nat.card (Seeds C) + n + 1 ≤ ∑ j ∈ range k, n.choose j := by
  obtain ⟨f,inj,hf⟩ := seedInjection he k hk top
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  let F := fun j => powersetCard (j+2) (univ : Finset (Fin n))
  let P := (range l).biUnion F
  have mem (a) : f a ∈ P := by
    obtain ⟨lo,hi,_⟩ := hf a
    exact mem_biUnion.mpr ⟨(f a).card - 2,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨subset_univ _,by omega⟩⟩
  have h := Fintype.card_le_of_injective (fun a => (⟨f a,mem a⟩ : P))
    (fun _ _ e => inj (congrArg Subtype.val e))
  rw [Fintype.card_coe] at h
  have sum : P.card ≤ ∑ j ∈ range l, n.choose (j+2) := by
    apply le_trans (card_biUnion_le)
    simp [F]
  rw [Nat.card_eq_fintype_card,show 2+l = l+1+1 by omega,sum_range_succ',sum_range_succ']
  simp only [Nat.zero_add,Nat.choose_zero_right,Nat.choose_one_right]
  exact Nat.add_le_add (Nat.add_le_add (h.trans sum) le_rfl) le_rfl

theorem sparseBound (hn : 8 ≤ n) (he : ∅ ∈ C) (h : RealizableIn C d)
    (top : ∀ a ∈ C, 3*a.card ≤ n+1) :
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k := by
  by_cases low : ∀ a ∈ C, a.card ≤ 3
  · exact threeSparse hn he h low
  push Not at low
  obtain ⟨a,ha,large⟩ := low
  obtain _ | m := n
  · omega
  have := top a ha
  let k := (m+2)/3
  have room := lowerRoom m k (by unfold k; omega) (by unfold k; omega)
  have budget := (levelBudget he k (by unfold k; omega) (by
    intro b hb
    have := top b hb
    unfold k
    omega)).trans room
  have nf : univ ∉ C := by
    intro bad
    have x := top _ bad
    rw [card_univ,Fintype.card_fin] at x
    omega
  let r := Nat.card (Seeds C) + 1
  refine ⟨r+m,by simp only [Nat.add_sub_cancel]; unfold r; omega,?_⟩
  exact fullSeedBound he nf h (by unfold r; omega) (by unfold r; omega)

end ClosedGrowth
end

theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro n hn C he top d real
  exact ClosedGrowth.sparseBound hn he real top
