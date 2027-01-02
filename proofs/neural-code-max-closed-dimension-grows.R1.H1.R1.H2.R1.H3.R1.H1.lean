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
One-coordinate restoration for Jeffs's closed code problem.
The cap argument adapts PythonProgrammer77's R3.restore, using the two sides
of a lift to let an old word and a new word share a base point.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R3.lean
-/

open Set Module
open scoped RealInnerProductSpace
namespace ClosedGrowth

variable {n d : ℕ}
abbrev Word (n : ℕ) := Finset (Fin n)
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An anchor bounds the labels that may occur near a cut. -/
def Safe (C B : Set (Word n)) (s b : Word n) : Prop :=
  s ⊆ b ∧ ∀ t ∈ B, t ⊆ b → t ∩ s ∈ C

theorem restoreLocal {C B : Set (Word n)} (he : ∅ ∈ C) (sub : B ⊆ C)
    (U : Fin n → Set (Space d)) (hU : Codes B U)
    (geom : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (p : C → Space d) (O₀ : C → Set (Space d))
    (op₀ : ∀ s, IsOpen (O₀ s)) (mem₀ : ∀ s, p s ∈ O₀ s)
    (hp : ∀ s, ∀ i ∈ s.val, p s ∈ U i)
    (ok : ∀ s, ∀ x ∈ O₀ s, ∀ w, (∀ i, x ∈ U i ↔ i ∈ w) → w ∩ s.val ∈ C)
    (distinct : ∀ s w, s ≠ w → (s.val ∈ B ↔ w.val ∈ B) → p s ≠ p w) :
    RealizableIn C (d+1) := by
  classical
  let E := Space d
  let F := E × ℝ
  obtain ⟨L,hL⟩ := (finite_range (fun s => ‖p s‖ ^ 2)).bddAbove
  let R := L + 1
  have lt (s : C) : ‖p s‖ ^ 2 < R :=
    lt_of_le_of_lt (hL (mem_range_self s)) (lt_add_one _)
  let P := ContinuousLinearMap.fst ℝ E ℝ
  let Y := ContinuousLinearMap.snd ℝ E ℝ
  let sign (s : C) : ℝ := if s.val ∈ B then 1 else -1
  let q : C → F := fun s => (p s, sign s * (‖p s‖ ^ 2 - R))
  let f := fun s => sign s • Y - (2 : ℝ) • (innerSL ℝ (p s)).comp P
  have sep (s w : C) (ne : s ≠ w) : f s (q s) < f s (q w) := by
    change sign s * (sign s * (‖p s‖ ^ 2 - R)) - 2 * ⟪p s, p s⟫ <
      sign s * (sign w * (‖p w‖ ^ 2 - R)) - 2 * ⟪p s, p w⟫
    rw [real_inner_self_eq_norm_sq]
    have diff : 0 < ‖p s - p w‖ ^ 2 ∨ ¬ (s.val ∈ B ↔ w.val ∈ B) := by
      by_cases h : s.val ∈ B ↔ w.val ∈ B
      · exact Or.inl (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (distinct s w ne h))))
      exact Or.inr h
    have nonneg := sq_nonneg ‖p s - p w‖
    rw [norm_sub_sq_real] at diff nonneg
    unfold sign
    by_cases a : s.val ∈ B <;> by_cases b : w.val ∈ B <;>
      simp only [a, b, if_true, if_false] <;>
      rcases diff with pos | h <;> first | linarith [lt w] | tauto
  let O := fun s => P ⁻¹' O₀ s
  have op (s) : IsOpen (O s) := (op₀ s).preimage P.continuous
  have mem (s) : q s ∈ O s := mem₀ s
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
  let e : EuclideanSpace ℝ (Fin (d+1)) ≃ₗ[ℝ] F :=
    LinearEquiv.ofFinrankEq _ _ (by simp [F,E,Space,finrank_prod])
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
    exact ⟨And.right,fun hi => ⟨hp s i hi,hi⟩⟩
  · rintro ⟨x,hx⟩
    let z := e x
    change ∀ i, z ∈ V i ↔ i ∈ a at hx
    by_cases hz : z ∈ K
    · obtain ⟨w,hw⟩ := pattern U (P z)
      have hwB := (hU w).mpr ⟨_,hw⟩
      by_cases h : ∀ s, z ∈ H s
      · have eq : a = w := Finset.ext fun i => (hx i).symm.trans
          (Iff.trans ⟨fun hi => hi.1.2, fun hi =>
            ⟨⟨hz,hi⟩,mem_iInter₂.mpr fun s _ => h s⟩⟩ (hw i))
        rw [eq]
        exact sub hwB
      · obtain ⟨s,hs⟩ := not_forall.mp h
        have eq : a = w ∩ s.val := by
          ext i
          rw [← hx,cap _ hz s hs,Finset.mem_inter,hw]
        rw [eq]
        exact ok s (P z) (locality z hz s hs).1 w hw
    · have eq : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
        hz ((hx i).mpr hi).1.1
      rwa [eq]

theorem restoreLift {C B : Set (Word n)} (he : ∅ ∈ C) (sub : B ⊆ C)
    (U : Fin n → Set (Space d)) (hU : Codes B U)
    (geom : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (p : C → Space d) (b : C → Word n)
    (hp : ∀ s i, p s ∈ U i ↔ i ∈ b s)
    (ok : ∀ s, Safe C B s.val (b s))
    (distinct : ∀ s w, s ≠ w → (s.val ∈ B ↔ w.val ∈ B) → p s ≠ p w) :
    RealizableIn C (d+1) := by
  classical
  let O := fun s : C => ⋂ i, ⋂ (_ : i ∉ b s), (U i)ᶜ
  have op (s) : IsOpen (O s) := isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => (geom i).1.isOpen_compl
  have mem (s) : p s ∈ O s := mem_iInter₂.mpr fun i hi h => hi ((hp s i).mp h)
  apply restoreLocal he sub U hU geom p O op mem
    (fun s i hi => (hp s i).mpr ((ok s).1 hi)) _ distinct
  intro s x hx w hw
  apply (ok s).2 w ((hU w).mpr ⟨x,hw⟩)
  intro i hi
  exact Classical.byContradiction fun no => mem_iInter₂.mp hx i no ((hw i).mpr hi)

-- Finite selection adapted from Qwert-ly's companion open-dimension proof.
-- https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/proofs/neural-code-max-open-dimension-grows.lean
-- Choose each point outside the finite set of earlier choices.
theorem selectDistinct {I : Type} [Finite I] (P : I → Space d → Prop)
    (fresh : ∀ i (s : Set (Space d)), s.Finite → ∃ x, P i x ∧ x ∉ s) :
    ∃ u : I → Space d, Function.Injective u ∧ ∀ i, P i (u i) := by
  classical
  have aux (s : Set I) (hs : s.Finite) :
      ∃ u : I → Space d, Set.InjOn u s ∧ ∀ i ∈ s, P i (u i) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i s hi hs ih =>
      obtain ⟨u, hin, hu⟩ := ih
      obtain ⟨x, hx, hxs⟩ := fresh i (u '' s) (hs.image u)
      let w := Function.update u i x
      have wi : w i = x := by simp [w]
      have ws {j} (hj : j ∈ s) : w j = u j :=
        Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
      refine ⟨w, ?_, ?_⟩
      · intro j hj k hk h
        rcases hj with rfl | hj <;> rcases hk with rfl | hk
        · rfl
        · exact (hxs ⟨_, hk, (ws hk).symm.trans (h.symm.trans wi)⟩).elim
        · exact (hxs ⟨_, hj, (ws hj).symm.trans (h.trans wi)⟩).elim
        · exact hin hj hk ((ws hj).symm.trans (h.trans (ws hk)))
      · intro j hj
        rcases hj with rfl | hj
        · rw [wi]
          exact hx
        · rw [ws hj]
          exact hu j hj
  obtain ⟨u, hin, hu⟩ := aux Set.univ (Set.finite_univ)
  exact ⟨u, Set.injOn_univ.mp hin, fun i => hu i trivial⟩


variable {C B : Set (Word n)}

/-- A label can move between two different containing words. -/
def Mobile (B : Set (Word n)) (s : Word n) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, s ⊆ a ∧ s ⊆ b ∧ a ≠ b

lemma other {s b : Word n} (h : Mobile B s) :
    ∃ a ∈ B, s ⊆ a ∧ a ≠ b := by
  obtain ⟨a,ha,c,hc,sa,sc,ne⟩ := h
  by_cases e : a = b
  · exact ⟨c,hc,sc,e ▸ ne.symm⟩
  exact ⟨a,ha,sa,e⟩

/-- Move a short distance towards another containing word. Closedness
keeps every previously absent neuron inactive near the start. -/
lemma fresh {s b : Word n} (hb : b ∈ B) (ok : Safe C B s b) (move : Mobile B s)
    (U : Fin n → Set (Space d)) (hU : Codes B U)
    (geom : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (S : Set (Space d)) (fin : S.Finite) :
    ∃ z, (∃ w, (∀ i, z ∈ U i ↔ i ∈ w) ∧ Safe C B s w) ∧ z ∉ S := by
  obtain ⟨a,ha,sa,ne⟩ := other (b := b) move
  obtain ⟨x,hx⟩ := (hU b).mp hb
  obtain ⟨y,hy⟩ := (hU a).mp ha
  have xy : x ≠ y := by
    rintro rfl
    exact ne (Finset.ext fun i => (hy i).symm.trans (hx i))
  let O := (⋂ i, ⋂ (_ : i ∉ b), (U i)ᶜ) ∩ (S \ {x})ᶜ
  have op : IsOpen O := (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => (geom i).1.isOpen_compl).inter
      (fin.sdiff.isClosed.isOpen_compl)
  have mem : x ∈ O := ⟨mem_iInter₂.mpr fun i hi h => hi ((hx i).mp h), by simp⟩
  have cl : x ∈ closure (openSegment ℝ x y) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨z,⟨oz,avoid⟩,hz⟩ := mem_closure_iff.mp cl O op mem
  obtain ⟨w,hw⟩ := pattern U z
  have wb : w ⊆ b := by
    intro i hi
    by_contra bad
    exact mem_iInter₂.mp oz i bad ((hw i).mpr hi)
  refine ⟨z,⟨w,hw,?_,fun t ht tw => ok.2 t ht (tw.trans wb)⟩,?_⟩
  · intro i hi
    exact (hw i).mp ((geom i).2.openSegment_subset ((hx i).mpr (ok.1 hi))
      ((hy i).mpr (sa hi)) hz)
  · intro h
    apply avoid
    refine ⟨h,?_⟩
    rintro (e : z = x)
    exact xy (left_mem_openSegment_iff.mp (e ▸ hz))

/-- Each old word may be the unique host of at most one missing label.
All other missing labels have a choice of witnesses. -/
theorem restoreOne (he : ∅ ∈ C) (sub : B ⊆ C) (hr : RealizableIn B d)
    (anchors : ∀ s ∈ C, ∃ b ∈ B, Safe C B s b)
    (single : ∀ s ∈ C \ B, ∀ t ∈ C \ B, ∀ b ∈ B, s ⊆ b → t ⊆ b →
      ¬ Mobile B s → ¬ Mobile B t → s = t) :
    RealizableIn C (d+1) := by
  classical
  obtain ⟨U,hU,geom⟩ := hr
  choose b hb safe using fun s : C => anchors s.val s.property
  choose x hx using fun a : B => (hU a.val).mp a.property
  let J := {s : C // s.val ∉ B ∧ Mobile B s.val}
  let P (j : J) (z : Space d) := (∃ w, (∀ i, z ∈ U i ↔ i ∈ w) ∧ Safe C B j.val.val w) ∧
    z ∉ range x
  have avail (j : J) (S : Set (Space d)) (fin : S.Finite) : ∃ z, P j z ∧ z ∉ S := by
    obtain ⟨z,hz,avoid⟩ := fresh (hb j.val) (safe j.val) j.property.2 U hU geom
      (S ∪ range x) (fin.union (finite_range x))
    exact ⟨z,⟨hz,fun h => avoid (.inr h)⟩,fun h => avoid (.inl h)⟩
  obtain ⟨u,inj,hu⟩ := selectDistinct P avail
  let p (s : C) := if sB : s.val ∈ B then x ⟨s.val,sB⟩ else
    if m : Mobile B s.val then u ⟨s,sB,m⟩ else x ⟨b s,hb s⟩
  have spec (s : C) : ∃ w, (∀ i, p s ∈ U i ↔ i ∈ w) ∧ Safe C B s.val w := by
    unfold p
    split
    next h => exact ⟨s.val,hx ⟨s.val,h⟩,Finset.Subset.refl _,fun t ht le => by
      rw [Finset.inter_eq_left.mpr le]; exact sub ht⟩
    next h =>
      split
      next m => exact (hu ⟨s,h,m⟩).1
      next => exact ⟨b s,hx ⟨b s,hb s⟩,safe s⟩
  choose w hw ok using spec
  apply restoreLift he sub U hU geom p w hw ok
  intro s t ne same eq
  have xi : Function.Injective x := by
    intro i j e
    exact Subtype.ext (Finset.ext fun a => (hx i a).symm.trans (by rw [e]; exact hx j a))
  by_cases h : s.val ∈ B
  · have g := same.mp h
    simp only [p,dif_pos h,dif_pos g] at eq
    exact ne (Subtype.ext (congrArg (fun a : B => a.val) (xi eq)))
  have g : t.val ∉ B := mt same.mpr h
  simp only [p,dif_neg h,dif_neg g] at eq
  split at eq <;> rename_i m <;> split at eq <;> rename_i k
  · exact ne (congrArg Subtype.val (inj eq))
  · exact (hu ⟨s,h,m⟩).2 ⟨_,eq.symm⟩
  · exact (hu ⟨t,g,k⟩).2 ⟨_,eq⟩
  · have e : b s = b t := congrArg Subtype.val (xi eq)
    exact ne (Subtype.ext (single s.val ⟨s.property,h⟩ t.val ⟨t.property,g⟩ (b t) (hb t)
      (e ▸ (safe s).1) (safe t).1 m k))

/-- A gap of two or more requires either a failed anchor or two
missing words forced to use the same unique host. -/
theorem obstruction (he : ∅ ∈ C) (sub : B ⊆ C) (hr : RealizableIn B d)
    (gap : ¬ RealizableIn C (d+1)) :
    (∃ s ∈ C, ∀ b ∈ B, s ⊆ b → ∃ t ∈ B, t ⊆ b ∧ t ∩ s ∉ C) ∨
    ∃ s ∈ C \ B, ∃ t ∈ C \ B, ∃ b ∈ B, s ⊆ b ∧ t ⊆ b ∧
      ¬ Mobile B s ∧ ¬ Mobile B t ∧ s ≠ t := by
  classical
  by_cases h : ∀ s ∈ C, ∃ b ∈ B, Safe C B s b
  · right
    by_contra! no
    exact gap (restoreOne he sub hr h no)
  · left
    unfold Safe at h
    push Not at h
    exact h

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
open Finset
open scoped Classical
namespace ClosedGrowth
variable {α ι : Type} [DecidableEq α]

theorem massStep (U : Finset α) (I : Finset ι) (A B : ι → Finset α)
    (inside : ∀ i ∈ I, A i ⊆ U ∧ B i ⊆ U)
    (own : ∀ i ∈ I, Disjoint (A i) (B i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ A i, x ∈ B j)
    (live : ∀ i ∈ I, (A i).Nonempty)
    (eq : ∑ i ∈ I, mass (A i) (B i) = 1) (y : α) (hy : y ∈ U) :
    ∑ i ∈ I.filter (fun i => y ∉ B i), mass ((A i).erase y) (B i) = 1 := by
  classical
  let f (x : α) := ∑ i ∈ I, if x ∉ B i then mass ((A i).erase x) (B i) else 0
  have each (x) (hx : x ∈ U) : f x ≤ 1 := by
    unfold f
    rw [← sum_filter]
    apply setPairs (U.erase x) _ (fun i => (A i).erase x) B
    · intro i hi
      obtain ⟨hi,xi⟩ := mem_filter.mp hi
      exact ⟨erase_subset_erase _ (inside i hi).1,subset_erase.mpr ⟨(inside i hi).2,xi⟩⟩
    · intro i hi
      exact (own i (mem_filter.mp hi).1).mono_left (erase_subset _ _)
    · intro i hi j hj ne
      obtain ⟨y,ya,yb⟩ := cross i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
      exact ⟨y,mem_erase.mpr ⟨fun e => (mem_filter.mp hj).2 (e ▸ yb),ya⟩,yb⟩
  have total : ∑ x ∈ U, f x = ∑ _x ∈ U, (1 : ℝ) := by
    unfold f
    rw [sum_comm]
    calc
      _ = ∑ i ∈ I, (U.card : ℝ) * mass (A i) (B i) := by
        apply sum_congr rfl
        intro i hi
        exact massErase U _ _ (inside i hi).1 (inside i hi).2 (own i hi) (live i hi)
      _ = _ := by rw [← mul_sum,eq]; simp
  rw [sum_filter]
  exact le_antisymm (each y hy) (le_of_not_gt fun bad =>
    (sum_lt_sum each ⟨y,hy,bad⟩).ne total)

theorem massGap (U : Finset α) (I : Finset ι) (A B : ι → Finset α)
    (inside : ∀ i ∈ I, A i ⊆ U ∧ B i ⊆ U)
    (own : ∀ i ∈ I, Disjoint (A i) (B i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ A i, x ∈ B j)
    (T : Finset α) (tu : T ⊆ U) (x : α) (xu : x ∈ U) (xt : x ∉ T)
    (avoid : ∀ i ∈ I, ¬ A i ⊆ T) (dead : ∀ i ∈ I, Disjoint T (B i) → x ∈ B i) :
    ∑ i ∈ I, mass (A i) (B i) < 1 := by
  classical
  induction T using Finset.induction_on generalizing I U A with
  | empty =>
    apply lt_of_le_of_ne (setPairs U I A B inside own cross)
    intro eq
    have live (i) (hi : i ∈ I) : (A i).Nonempty :=
      nonempty_iff_ne_empty.mpr fun e => avoid i hi (by rw [e])
    have next := massStep U I A B inside own cross live eq x xu
    have none : I.filter (fun i => x ∉ B i) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun i h => (mem_filter.mp h).2 (dead i (mem_filter.mp h).1 (by simp))
    rw [none,sum_empty] at next
    exact zero_ne_one next
  | @insert y T yt ih =>
    apply lt_of_le_of_ne (setPairs U I A B inside own cross)
    intro eq
    have live (i) (hi : i ∈ I) : (A i).Nonempty :=
      nonempty_iff_ne_empty.mpr fun e => avoid i hi (by rw [e]; simp)
    have next := massStep U I A B inside own cross live eq y (tu (mem_insert_self _ _))
    have xy : x ≠ y := fun e => xt (mem_insert.mpr (Or.inl e))
    refine (ih (U.erase y) (I.filter fun i => y ∉ B i) (fun i => (A i).erase y)
      ?_ ?_ ?_ ?_ (mem_erase.mpr ⟨xy,xu⟩) (fun h => xt (mem_insert_of_mem h)) ?_ ?_).ne next
    · intro i hi
      obtain ⟨hi,yi⟩ := mem_filter.mp hi
      exact ⟨erase_subset_erase _ (inside i hi).1,subset_erase.mpr ⟨(inside i hi).2,yi⟩⟩
    · intro i hi
      exact (own i (mem_filter.mp hi).1).mono_left (erase_subset _ _)
    · intro i hi j hj ne
      obtain ⟨z,za,zb⟩ := cross i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
      exact ⟨z,mem_erase.mpr ⟨fun e => (mem_filter.mp hj).2 (e ▸ zb),za⟩,zb⟩
    · exact subset_erase.mpr ⟨fun _ h => tu (mem_insert_of_mem h),yt⟩
    · intro i hi le
      apply avoid i (mem_filter.mp hi).1
      intro z hz
      by_cases e : z = y
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (le (mem_erase.mpr ⟨e,hz⟩))
    · intro i hi h
      apply dead i (mem_filter.mp hi).1
      exact disjoint_insert_left.mpr ⟨(mem_filter.mp hi).2,h⟩

end ClosedGrowth
end

section
open Finset
open scoped Classical
namespace ClosedGrowth
variable {α ι : Type}

/-- Uniform bound when at most m letters can occur in any pair. -/
theorem pairCountGap (I : Finset ι) (A B : ι → Finset α) (m : ℕ)
    (size : ∀ i ∈ I, (A i).card + (B i).card ≤ m)
    (gap : ∑ i ∈ I, mass (A i) (B i) < 1) :
    I.card < m.choose (m/2) := by
  have hp : (0 : ℝ) < (m.choose (m/2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m/2 ≤ m by omega)
  have h : ∑ _i ∈ I, 1 / (m.choose (m/2) : ℝ) < 1 := by
    refine lt_of_le_of_lt (sum_le_sum ?_) gap
    intro i hi
    unfold mass
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.choose_pos (Nat.le_add_right (A i).card (B i).card)
    · exact_mod_cast (Nat.choose_le_choose (A i).card (size i hi)).trans
        (Nat.choose_le_middle _ m)
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_lt_iff₀ hp,one_mul] at h
  exact_mod_cast h

/-- If even one maximal word omits each possible deleted letter, the
set-pairs bound is strict. Only the sampled maxima need private ridges. -/
theorem tagGap [DecidableEq α] [Fintype α] (F : Finset (Finset α)) (C : Set (Finset α))
    (maxF : ∀ M ∈ F, Maximal (· ∈ C) M)
    (tag : ∀ M ∈ F, ∃ i ∈ M, (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) ∧
      ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) :
    F.card < (Fintype.card α - 1).choose ((Fintype.card α - 1)/2) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | non
  · rw [card_empty]
    exact Nat.choose_pos (by omega)
  obtain ⟨L,hl⟩ := non
  have : Nonempty α := ⟨(tag L hl).choose⟩
  let _ : Inhabited α := Classical.inhabited_of_nonempty this
  choose! i hi priv omits using tag
  let A (M : Finset α) := M.erase (i M)
  have sub (M) : A M ⊆ M := erase_subset _ _
  have inside : ∀ M ∈ F, A M ⊆ univ ∧ Mᶜ ⊆ univ :=
    fun _ _ => ⟨subset_univ _,subset_univ _⟩
  have own : ∀ M ∈ F, Disjoint (A M) Mᶜ :=
    fun M _ => disjoint_left.mpr fun y hy yc => (mem_compl.mp yc) (sub M hy)
  have cross : ∀ M ∈ F, ∀ N ∈ F, M ≠ N → ∃ x ∈ A M, x ∈ Nᶜ := by
    intro M hm N hn ne
    by_contra! no
    exact ne.symm (priv M hm N (maxF N hn) fun y hy =>
      not_not.mp fun yn => no y hy (mem_compl.mpr yn))
  apply pairCountGap F A (fun N => Nᶜ)
  · intro M hm
    have e := card_erase_add_one (hi M hm)
    have := card_le_univ M
    unfold A
    rw [card_compl]
    omega
  apply lt_of_le_of_ne (setPairs univ F A (fun N => Nᶜ) inside own cross)
  intro eq
  obtain ⟨P,hp,small⟩ := F.exists_min_image (fun M => (A M).card) ⟨L,hl⟩
  obtain ⟨N,hn,out⟩ := omits P hp
  let G := F.filter fun M => i M = i P ∧ (A M).card = (A P).card
  obtain ⟨M,mg,best⟩ := G.exists_max_image (fun M => (A M ∩ N).card)
    ⟨P,mem_filter.mpr ⟨hp,rfl,rfl⟩⟩
  obtain ⟨hm,same,sz⟩ := mem_filter.mp mg
  have om : i M ∉ N := fun h => out (same ▸ h)
  have diff : M ≠ N := fun e => om (e ▸ hi M hm)
  obtain ⟨j,ja,jn⟩ := not_subset.mp (show ¬ A M ⊆ N from
    fun le => diff.symm (priv M hm N hn le))
  obtain ⟨x,xn,xm⟩ := not_subset.mp (show ¬ N ⊆ M from
    fun le => diff (Finset.Subset.antisymm (hn.2 (maxF M hm).1 le) le))
  let D := (A M).erase j
  have dex : D ⊆ M := (erase_subset _ _).trans (sub M)
  have exchange (y : α) (ym : y ∉ M) : ∃ K ∈ F, A K = insert y D := by
    have large : (insert y D).card = (A P).card := by
      rw [card_insert_of_notMem (fun h => ym (dex h)),← sz]
      exact card_erase_add_one ja
    by_contra! no
    refine (massGap univ F A (fun K => Kᶜ) inside own cross (insert y D)
      (subset_univ _) j (mem_univ _) ?_ ?_ ?_).ne eq
    · exact fun h => (mem_insert.mp h).elim (fun e => ym (e ▸ sub M ja))
        (notMem_erase _ _)
    · intro K hk le
      exact no K hk (eq_of_subset_of_card_le le (large.le.trans (small K hk)))
    · intro K hk dis
      have inc : insert y D ⊆ K := fun z hz => not_not.mp fun zk =>
        disjoint_left.mp dis hz (mem_compl.mpr zk)
      apply mem_compl.mpr
      intro jk
      have e := priv M hm K (maxF K hk) (fun z hz => by
        by_cases zj : z = j
        · exact zj.symm ▸ jk
        exact inc (mem_insert_of_mem (mem_erase.mpr ⟨zj,hz⟩)))
      exact ym (e ▸ inc (mem_insert_self _ _))
  obtain ⟨K,hk,ak⟩ := exchange x xm
  have ik : i K = i M := by
    by_contra ne
    have km : i K ∉ M := by
      intro h
      have e := priv M hm K (maxF K hk) (fun z hz => by
        by_cases zj : z = j
        · have e : i K = j := by
            by_contra hne
            have a : i K ∈ A K := ak.symm ▸ mem_insert_of_mem
              (show i K ∈ D from mem_erase.mpr ⟨hne,mem_erase.mpr ⟨ne,h⟩⟩)
            exact notMem_erase _ _ a
          exact (zj.trans e.symm).symm ▸ hi K hk
        apply sub K
        rw [ak]
        exact mem_insert_of_mem (mem_erase.mpr ⟨zj,hz⟩))
      exact ne (congrArg i e)
    obtain ⟨Q,hq,aq⟩ := exchange (i K) km
    have e := priv Q hq K (maxF K hk) (by
      change A Q ⊆ K
      rw [aq]
      exact insert_subset (hi K hk) (fun z hz => sub K (ak.symm ▸ mem_insert_of_mem hz)))
    have a : i K ∈ A Q := by rw [aq]; exact mem_insert_self _ _
    rw [← e] at a
    exact notMem_erase _ _ a
  have kg : K ∈ G := by
    refine mem_filter.mpr ⟨hk,ik.trans same,?_⟩
    rw [ak,card_insert_of_notMem (fun h => xm (dex h)),← sz]
    exact card_erase_add_one ja
  apply (best K kg).not_gt
  apply card_lt_card
  rw [ak]
  refine ⟨fun z hz => ?_,fun le => xm (sub M (mem_inter.mp (le
    (mem_inter.mpr ⟨mem_insert_self _ _,xn⟩))).1)⟩
  obtain ⟨za,zn⟩ := mem_inter.mp hz
  exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun e => jn (e ▸ zn),za⟩),zn⟩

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
/-! Uniform expansion preserves every singleton exclusion simultaneously. -/
open Set Metric Filter
open scoped Classical Topology
namespace ClosedGrowth
variable {n d : ℕ} {C B : Set (Word n)}

/-- All words with a common interior witness in a legal arrangement
can be restored simultaneously at a cost of one dimension. -/
theorem restoreInterior (he : ∅ ∈ C) (hd : 1 ≤ d)
    (V : Fin n → Set (Space d)) (geo : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i))
    (legal : ∀ x w, (∀ i, x ∈ V i ↔ i ∈ w) → w ∈ C)
    (hosts : ∀ a ∈ C, ∃ x, ∀ i ∈ a, x ∈ interior (V i)) :
    RealizableIn C (d+1) := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let O (s : C) := ⋂ i, ⋂ (_ : i ∈ s.val), interior (V i)
  have op (s) : IsOpen (O s) := isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_interior
  have avail (s : C) (T : Set (Space d)) (fin : T.Finite) : ∃ x, x ∈ O s ∧ x ∉ T := by
    obtain ⟨x,hx⟩ := hosts _ s.property
    exact (infinite_of_mem_nhds x ((op s).mem_nhds (mem_iInter₂.mpr hx))).exists_notMem_finite fin
  obtain ⟨p,inj,mem⟩ := selectDistinct (fun s x => x ∈ O s) avail
  let A := {w : Word n | ∃ x, ∀ i, x ∈ V i ↔ i ∈ w}
  have ac : A ⊆ C := by rintro w ⟨x,hx⟩; exact legal x w hx
  apply restoreLocal (B := A) he ac V (fun _ => Iff.rfl) geo p O op mem
    (fun s i hi => interior_subset (mem_iInter₂.mp (mem s) i hi)) _ (fun s t ne _ => inj.ne ne)
  intro s x hx w hw
  have sw : s.val ⊆ w := fun i hi => (hw i).mp (interior_subset (mem_iInter₂.mp hx i hi))
  rw [Finset.inter_eq_right.mpr sw]
  exact s.property

/-- A missing face stays absent under uniform expansion if some letter
in it has no witness supported inside that face. -/
theorem unionExpansion (he : ∅ ∈ B) (sub : B ⊆ C) (h : RealizableIn B d)
    (hd : 1 ≤ d) (holes : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C →
      ∃ i ∈ t, ∀ b ∈ B, i ∈ b → ¬ b ⊆ t)
    (cofinal : ∀ a ∈ C, ∃ b ∈ B, a ⊆ b) : RealizableIn C (d+1) := by
  classical
  obtain ⟨U,hu,geo⟩ := compactModel he h
  have faces : ∀ x, ∃ a ∈ B, ∀ i, x ∈ U i → i ∈ a := by
    intro x
    obtain ⟨a,ha⟩ := pattern U x
    exact ⟨a,(hu a).mpr ⟨x,ha⟩,fun i => (ha i).mp⟩
  obtain ⟨W,_,_,_,wide,_,nerve⟩ := enlargeFaces U faces geo ∅ finite_empty Finset.univ
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, cthickening δ (U i) ⊆ W i := by
    apply eventually_all.mpr
    intro i
    obtain ⟨r,rp,rs⟩ := (geo i).1.exists_cthickening_subset_open
      isOpen_interior (wide i (Finset.mem_univ _))
    exact (eventually_lt_nhds rp |>.filter_mono nhdsWithin_le_nhds).mono fun δ hδ =>
      (cthickening_mono (le_of_lt hδ) _).trans (rs.trans interior_subset)
  obtain ⟨δ,tiny,pos⟩ := (small.and self_mem_nhdsWithin).exists
  change 0 < δ at pos
  let V := fun i => cthickening δ (U i)
  apply restoreInterior (sub he) hd V (fun i => ⟨isClosed_cthickening,(geo i).2.cthickening δ⟩)
  · intro x w hw
    obtain ⟨a,ha,xa⟩ := nerve x
    have wa : w ⊆ a := fun i hi => xa i (tiny i ((hw i).mpr hi))
    by_contra no
    obtain ⟨i,iw,lost⟩ := holes a (sub ha) w wa no
    have v := (hw i).mpr iw
    rw [show V i = ⋃ y ∈ U i, closedBall y δ from
      (geo i).1.cthickening_eq_biUnion_closedBall pos.le] at v
    obtain ⟨y,yi,yx⟩ := mem_iUnion₂.mp v
    obtain ⟨b,hb⟩ := pattern U y
    apply lost b ((hu b).mpr ⟨y,hb⟩) ((hb i).mp yi)
    exact fun j hj => (hw j).mp (closedBall_subset_cthickening ((hb j).mpr hj) δ yx)
  · intro a ha
    obtain ⟨b,hb,ab⟩ := cofinal a ha
    obtain ⟨x,hx⟩ := (hu b).mp hb
    exact ⟨x,fun i hi => thickening_subset_interior_cthickening δ _
      (self_subset_thickening pos _ ((hx i).mpr (ab hi)))⟩

theorem singletonExpansion (he : ∅ ∈ B) (sub : B ⊆ C) (h : RealizableIn B d)
    (hd : 1 ≤ d) (holes : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C → ∃ i, t = {i})
    (cofinal : ∀ a ∈ C, ∃ b ∈ B, a ⊆ b) : RealizableIn C (d+1) := by
  apply unionExpansion he sub h hd _ cofinal
  intro a ha t ta miss
  obtain ⟨i,rfl⟩ := holes a ha t ta miss
  refine ⟨i,Finset.mem_singleton_self _,fun b hb ib le => ?_⟩
  exact miss ((Finset.Subset.antisymm le (Finset.singleton_subset_iff.mpr ib)) ▸ sub hb)

end ClosedGrowth
end

section
/-! Preserve forbidden patterns by enlarging fields in stages. -/
open Set Metric
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C B : Set (Word n)}

def Shield (C : Set (Word n)) (J t : Word n) :=
  ∀ b ∈ C, t \ J ⊆ b → ∃ j ∈ J, j ∉ t ∧ j ∈ b

def Covered (U : Fin n → Set (Space d)) (t : Word n) :=
  ∀ x, (∀ i ∈ t, x ∈ U i) → ∃ j ∉ t, x ∈ interior (U j)

/-- One stage can preserve any finite collection of interior covers. -/
theorem widen (U : Fin n → Set (Space d))
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i)) (J : Word n) :
    ∃ V : Fin n → Set (Space d), (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (∀ i, U i ⊆ V i) ∧ (∀ i ∉ J, V i = U i) ∧
      (∀ i ∈ J, U i ⊆ interior (V i)) ∧ ∀ t, Covered U t → Covered V t := by
  induction J using Finset.induction_on with
  | empty => exact ⟨U,geo,fun _ => Subset.rfl,fun _ _ => rfl,by simp,fun _ => id⟩
  | @insert i J hi ih =>
    obtain ⟨V,gv,uv,eq,op,keep⟩ := ih
    let O : Set (Space d) := ⋂ t : {t // Covered V t},
      ((⋃ j, ⋃ (_ : j ∈ t.val.erase i), (V j)ᶜ) ∪
        (⋃ j, ⋃ (_ : j ∉ t.val), interior (V j)))
    have oo : IsOpen O := isOpen_iInter_of_finite fun t =>
      (isOpen_iUnion fun j => isOpen_iUnion fun _ => (gv j).1.isClosed.isOpen_compl).union
        (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior)
    have vo : V i ⊆ O := by
      intro x xi
      refine mem_iInter.mpr fun t => ?_
      by_cases h : ∀ j ∈ t.val, x ∈ V j
      · obtain ⟨j,hj,xj⟩ := t.property x h
        exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,xj⟩)
      push Not at h
      obtain ⟨j,hj,xj⟩ := h
      exact Or.inl (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨fun e => xj (e.symm ▸ xi),hj⟩,xj⟩)
    obtain ⟨δ,pos,sub⟩ := (gv i).1.exists_cthickening_subset_open oo vo
    let W := fun j => if j = i then cthickening δ (V i) else V j
    have vw (j) : V j ⊆ W j := by
      by_cases h : j = i
      · subst j
        simpa [W] using (self_subset_cthickening (δ := δ) (V i))
      · simp [W,h]
    refine ⟨W,?_,fun j => (uv j).trans (vw j),?_,?_,?_⟩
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
      · exact (op j h).trans (interior_mono (vw j))
    · intro t ht x xw
      suffices h : ∃ j ∉ t, x ∈ interior (V j) by
        obtain ⟨j,hj,xj⟩ := h
        exact ⟨j,hj,interior_mono (vw j) xj⟩
      by_cases it : i ∈ t
      · have xi : x ∈ cthickening δ (V i) := by simpa [W] using xw i it
        rcases mem_iInter.mp (sub xi) ⟨t,keep t ht⟩ with miss | done
        · obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp miss
          obtain ⟨ne,jt⟩ := Finset.mem_erase.mp hj
          exact (xj (by simpa [W,ne] using xw j jt)).elim
        obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp done
        exact ⟨j,hj,xj⟩
      apply keep t ht x
      intro j hj
      have ne : j ≠ i := fun e => it (e ▸ hj)
      simpa [W,ne] using xw j hj

/-- A sequence of nested sets of already enlarged letters. At each
stage, every old witness covering the remaining part of t supplies
an interior letter outside t. Earlier guarantees persist. -/
theorem flagModel (U : Fin n → Set (Space d)) (hu : Codes B U)
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i))
    (J : ℕ → Word n) (mono : Monotone J) (k : ℕ) :
    ∃ V : Fin n → Set (Space d), (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (∀ i, U i ⊆ V i) ∧ (∀ i ∉ J k, V i = U i) ∧
      ∀ t, (∃ l ≤ k, Shield B (J l) t) → Covered V t := by
  induction k with
  | zero =>
    obtain ⟨V,gv,uv,eq,op,_⟩ := widen U geo (J 0)
    refine ⟨V,gv,uv,eq,?_⟩
    rintro t ⟨l,hl,sh⟩ x hx
    obtain rfl : l = 0 := by omega
    obtain ⟨b,hb⟩ := pattern U x
    obtain ⟨j,hj,jt,jb⟩ := sh b ((hu b).mpr ⟨x,hb⟩) (by
      intro i hi
      obtain ⟨it,ij⟩ := Finset.mem_sdiff.mp hi
      exact (hb i).mp (by rw [← eq i ij]; exact hx i it))
    exact ⟨j,jt,op j hj ((hb j).mpr jb)⟩
  | succ k ih =>
    obtain ⟨V,gv,uv,eq,haveOld⟩ := ih
    obtain ⟨W,gw,vw,fixW,op,keep⟩ := widen V gv (J (k+1))
    have fixed (i) (hi : i ∉ J (k+1)) : W i = U i :=
      (fixW i hi).trans (eq i (fun h => hi (mono (Nat.le_succ k) h)))
    refine ⟨W,gw,fun i => (uv i).trans (vw i),fixed,?_⟩
    rintro t ⟨l,hl,sh⟩
    rcases hl.eq_or_lt with rfl | lt
    · intro x hx
      obtain ⟨b,hb⟩ := pattern U x
      obtain ⟨j,hj,jt,jb⟩ := sh b ((hu b).mpr ⟨x,hb⟩) (by
        intro i hi
        obtain ⟨it,ij⟩ := Finset.mem_sdiff.mp hi
        exact (hb i).mp (by rw [← fixed i ij]; exact hx i it))
      exact ⟨j,jt,op j hj (uv j ((hb j).mpr jb))⟩
    exact keep t (haveOld t ⟨l,by omega,sh⟩)

theorem flagExpansion (he : ∅ ∈ B) (sub : B ⊆ C) (h : RealizableIn B d)
    (hd : 1 ≤ d) (J : ℕ → Word n) (mono : Monotone J) (k : ℕ)
    (avoid : ∀ t, t ∉ C → ∃ l ≤ k, Shield B (J l) t)
    (cofinal : ∀ a ∈ C, ∃ b ∈ B, a ⊆ b) : RealizableIn C (d+1) := by
  obtain ⟨U,hu,geo⟩ := compactModel he h
  obtain ⟨V,gv,uv,_,old⟩ := flagModel U hu geo J mono k
  obtain ⟨W,gw,_,_,op,keep⟩ := widen V gv Finset.univ
  apply restoreInterior (sub he) hd W (fun i => ⟨(gw i).1.isClosed,(gw i).2⟩)
  · intro x w hw
    by_contra no
    obtain ⟨j,hj,xj⟩ := keep w (old w (avoid w no)) x (fun i hi => (hw i).mpr hi)
    exact hj ((hw j).mp (interior_subset xj))
  · intro a ha
    obtain ⟨b,hb,ab⟩ := cofinal a ha
    obtain ⟨x,hx⟩ := (hu b).mp hb
    exact ⟨x,fun i hi => op i (Finset.mem_univ _) (uv i ((hx i).mpr (ab hi)))⟩

end ClosedGrowth
end

section
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C : Set (Word n)}

def Tagged (C : Set (Word n)) (M : Word n) : Prop :=
  ∃ i ∈ M, (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) ∧
    ∃ N, Maximal (· ∈ C) N ∧ i ∉ N

/-- Sample only those maxima with a private ridge whose deleted letter
is omitted by another maximum. The equality case of set pairs is excluded. -/
theorem taggedSample (hn : 4 ≤ n) (he : ∅ ∈ C) (h : RealizableIn C d)
    (active : ∀ M, Maximal (· ∈ C) M → Tagged C M ∨ ∃ s ⊆ M, s ∉ C ∧
      ∀ i ∈ M, i ∉ s → ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) :
    ∃ k, 1 ≤ k ∧ k+1 < (n-1).choose ((n-1)/2) ∧
      ∃ A, ∅ ∈ A ∧ A ⊆ C ∧ RealizableIn A k ∧ ∀ a ∈ C, ∃ b ∈ A, a ⊆ b := by
  classical
  let w := (n-1).choose ((n-1)/2)
  have big : 3 ≤ w := by
    have a := Nat.choose_le_middle 1 (n-1)
    rw [Nat.choose_one_right] at a
    exact le_trans (by omega) a
  let S := {M | Maximal (· ∈ C) M ∧ Tagged C M}
  have size : Nat.card S < w := by
    rw [Nat.card_eq_fintype_card,← (Set.toFinite S).card_toFinset]
    have count := tagGap (Set.toFinite S).toFinset C
      (fun _ hm => ((Set.toFinite S).mem_toFinset.mp hm).1)
      (fun _ hm => ((Set.toFinite S).mem_toFinset.mp hm).2)
    rw [Fintype.card_fin] at count
    exact count
  obtain ⟨A,ae,sa,ac,kept,ar⟩ := sample (S := S) (r := w-2) he h
    (fun _ hm => hm.1.1) (by omega) (by omega) (by
      intro M hm
      rcases active M hm.1 with tag | ⟨s,sm,miss,omits⟩
      · obtain ⟨s,sm,miss⟩ := hm.2
        exact ⟨s,sm,miss,fun i _ _ _ => ⟨M,⟨hm.1,tag⟩,Finset.erase_subset _ _⟩⟩
      exact ⟨s,sm,miss,fun i hi ni priv =>
        ⟨M,⟨hm.1,i,hi,priv,omits i hi ni⟩,Finset.erase_subset _ _⟩⟩)
  refine ⟨w-2,by omega,show w-2+1 < w by omega,A,ae,ac,ar,?_⟩
  intro a ha
  obtain ⟨M,am,hm⟩ := (Set.toFinite C).exists_le_maximal ha
  rcases active M hm with tag | ⟨s,sm,no,_⟩
  · exact ⟨M,sa ⟨hm,tag⟩,am⟩
  exact ⟨M,kept M ⟨hm,s,sm,no⟩,am⟩

theorem unionBound (hn : 4 ≤ n) (he : ∅ ∈ C) (h : RealizableIn C d)
    (holes : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C →
      ∃ i ∈ t, ∀ b ∈ C, i ∈ b → ¬ b ⊆ t)
    (active : ∀ M, Maximal (· ∈ C) M → Tagged C M ∨ ∃ s ⊆ M, s ∉ C ∧
      ∀ i ∈ M, i ∉ s → ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) :
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k := by
  obtain ⟨k,hk,lt,A,ae,ac,ar,cof⟩ := taggedSample hn he h active
  refine ⟨k+1,lt,unionExpansion ae ac ar hk ?_ cof⟩
  intro a ha t ta no
  obtain ⟨i,hi,kill⟩ := holes a ha t ta no
  exact ⟨i,hi,fun b hb => kill b (ac hb)⟩

theorem flagBound (hn : 4 ≤ n) (he : ∅ ∈ C) (h : RealizableIn C d)
    (J : ℕ → Word n) (mono : Monotone J) (m : ℕ)
    (avoid : ∀ t, t ∉ C → ∃ l ≤ m, Shield C (J l) t)
    (active : ∀ M, Maximal (· ∈ C) M → Tagged C M ∨ ∃ s ⊆ M, s ∉ C ∧
      ∀ i ∈ M, i ∉ s → ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) :
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k := by
  obtain ⟨k,hk,lt,A,ae,ac,ar,cof⟩ := taggedSample hn he h active
  refine ⟨k+1,lt,flagExpansion ae ac ar hk J mono m ?_ cof⟩
  intro t no
  obtain ⟨l,le,sh⟩ := avoid t no
  exact ⟨l,le,fun b hb => sh b (ac hb)⟩

/-- Every untagged maximum touches a missing singleton, and one missing singleton
is itself an intersection of maxima. -/
theorem singletonBound (hn : 4 ≤ n) (he : ∅ ∈ C) (h : RealizableIn C d)
    (holes : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C → ∃ i, t = {i})
    (touch : ∀ M, Maximal (· ∈ C) M → Tagged C M ∨ ∃ j ∈ M, ({j} : Word n) ∉ C)
    (j : Fin n) (missing : ({j} : Word n) ∉ C)
    (avoid : ∀ i ≠ j, ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) :
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k := by
  apply unionBound hn he h
  · intro a ha t ta no
    obtain ⟨i,rfl⟩ := holes a ha t ta no
    refine ⟨i,Finset.mem_singleton_self _,fun b hb ib le => ?_⟩
    exact no ((Finset.Subset.antisymm le (Finset.singleton_subset_iff.mpr ib)) ▸ hb)
  · intro M hm
    by_cases jm : j ∈ M
    · exact Or.inr ⟨{j},Finset.singleton_subset_iff.mpr jm,missing,
        fun i _ ni => avoid i (fun e => ni (Finset.mem_singleton.mpr e))⟩
    rcases touch M hm with tag | ⟨k,km,no⟩
    · exact Or.inl tag
    exact Or.inr ⟨{k},Finset.singleton_subset_iff.mpr km,no,
      fun i hi _ => avoid i (fun e => jm (e ▸ hi))⟩

end ClosedGrowth
end

theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro n hn C he h d real
  rcases h.1 with holes | ⟨J,mono,m,avoid⟩
  · exact ClosedGrowth.unionBound hn he real holes h.2
  · exact ClosedGrowth.flagBound hn he real J mono m avoid h.2
