import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://arxiv.org/abs/2111.01010
-- The last lemma proves a stronger statement for all n at least six.
-- We only need the maximal intersection condition, the empty word and
-- absence of the full word. The ranges n = 6 or n at least 9 and n = 7,8
-- use two different bounds, combined below with the geometry of tags.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401068
-- We use the geometric construction and certificate from this reduction.
-- The compact model and maximal word lemmas already occur in the import.

namespace CompleteCodes
open OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
open Set Module Metric ContinuousLinearMap
open scoped RealInnerProductSpace
variable {n d r : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400182 (@PythonProgrammer77)
/-- Small disjoint caps on a finite polytope, inside prescribed neighborhoods.
Only the vertices need to be exposed by the supplied linear functionals. -/
lemma exposedCuts {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]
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

/-- Give every word a private cap in a neighborhood on which it is
contained in the original pattern. Only patterns in the hull matter. -/
lemma exposedPatches {C : Set (Finset (Fin n))} (he : ∅ ∈ C)
    (q : C → EuclideanSpace ℝ (Fin r))
    (f : C → EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ)
    (sep : ∀ s t, s ≠ t → f s (q s) < f s (q t))
    (O : C → Set (EuclideanSpace ℝ (Fin r))) (op : ∀ s, IsOpen (O s))
    (mem : ∀ s, q s ∈ O s)
    (V : Fin n → Set (EuclideanSpace ℝ (Fin r)))
    (vc : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i))
    (inside : ∀ s : C, ∀ z ∈ O s, ∀ i ∈ s.val, z ∈ V i)
    (old : ∀ z ∈ convexHull ℝ (range q), ∀ a : Finset (Fin n),
      (∀ i, z ∈ V i ↔ i ∈ a) → a ∈ C) : RealizableIn C r := by
  classical
  obtain ⟨H,hH,out,locality⟩ := exposedCuts q f sep O op mem
  let K := convexHull ℝ (range q)
  let U (i : Fin n) := (K ∩ V i) ∩ ⋂ s : C, ⋂ (_ : i ∉ s.val), H s
  have reg (i) : IsClosed (U i) ∧ Convex ℝ (U i) :=
    ⟨(((finite_range q).isCompact_convexHull ℝ).isClosed.inter (vc i).1).inter
        (isClosed_iInter fun s => isClosed_iInter fun _ => (hH s).1),
      ((convex_convexHull ℝ _).inter (vc i).2).inter
        (convex_iInter fun s => convex_iInter fun _ => (hH s).2)⟩
  have cap (z) (hz : z ∈ K) (s : C) (hs' : z ∉ H s) (i : Fin n) :
      z ∈ U i ↔ i ∈ s.val := by
    constructor
    · rintro ⟨_,cut⟩
      exact Classical.byContradiction fun bad => hs' (mem_iInter₂.mp cut s bad)
    · intro h
      obtain ⟨hw,ho⟩ := locality z hz s hs'
      exact ⟨⟨hz,inside s z hw i h⟩,mem_iInter₂.mpr fun w hw' =>
        ho w (fun e => hw' (e ▸ h))⟩
  refine ⟨U,?_,reg⟩
  intro a
  constructor
  · intro ha
    let s : C := ⟨a,ha⟩
    exact ⟨q s,cap _ (subset_convexHull ℝ _ (mem_range_self _)) s (out s)⟩
  · rintro ⟨z,hz⟩
    by_cases hk : z ∈ K
    · by_cases h : ∀ s, z ∈ H s
      · exact old z hk a (fun i => ⟨fun hi => (hz i).mp ⟨⟨hk,hi⟩,mem_iInter₂.mpr fun s _ => h s⟩,
          fun hi => ((hz i).mpr hi).1.2⟩)
      · obtain ⟨s,hs'⟩ := not_forall.mp h
        have eq : a = s.val := Finset.ext fun i => (hz i).symm.trans (cap _ hk s hs' i)
        exact eq.symm ▸ s.property
    · have eq : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi' =>
        hk ((hz i).mpr hi').1.1
      rwa [eq]

/-- Split an exposed vertex into arbitrarily many nearby exposed vertices.
Each new outward normal strictly exposes the chosen old vertex and is
also a distinct unit vector. Use one common small displacement. -/
lemma splitVertices {I J : Type} [Finite I] [Finite J] (hr : 2 ≤ r)
    (p : I → EuclideanSpace ℝ (Fin r)) (b : J → I)
    (ex : ∀ i, ∃ f : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ, ∀ j, i ≠ j → f (p j) < f (p i))
    (W : I → Set (EuclideanSpace ℝ (Fin r))) (op : ∀ i, IsOpen (W i))
    (hp : ∀ i, p i ∈ W i) :
    ∃ (q : J → EuclideanSpace ℝ (Fin r)) (g : J → EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ),
      (∀ s t, s ≠ t → g s (q s) < g s (q t)) ∧ ∀ s, q s ∈ W (b s) := by
  classical
  let E := EuclideanSpace ℝ (Fin r)
  let D := fun i => ⋂ j, ⋂ (_ : i ≠ j), {u : E | ⟪u,p j⟫ < ⟪u,p i⟫}
  have dop (i) : IsOpen (D i) := isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
  have unit (i) : ∃ u : E, ‖u‖ = 1 ∧ u ∈ D i := by
    obtain ⟨f,hf⟩ := ex i
    let v := (InnerProductSpace.toDual ℝ E).symm f
    have spec (x : E) : ⟪v,x⟫ = f x := InnerProductSpace.toDual_symm_apply
    by_cases zero : v = 0
    · let a : Fin r := ⟨0,by omega⟩
      refine ⟨EuclideanSpace.single a 1,by simp [E],mem_iInter₂.mpr fun j nej => ?_⟩
      have bad := hf j nej
      rw [← spec,← spec,zero,inner_zero_left,inner_zero_left] at bad
      exact (lt_irrefl _ bad).elim
    · refine ⟨NormedSpace.normalize v,NormedSpace.norm_normalize zero,mem_iInter₂.mpr fun j ne => ?_⟩
      change ⟪‖v‖⁻¹ • v,p j⟫ < ⟪‖v‖⁻¹ • v,p i⟫
      rw [real_inner_smul_left,real_inner_smul_left,spec,spec]
      exact mul_lt_mul_of_pos_left (hf j ne) (inv_pos.mpr (norm_pos_iff.mpr zero))
  have fresh (s : J) (A : Set E) (h : A.Finite) :
      ∃ u, (‖u‖ = 1 ∧ u ∈ D (b s)) ∧ u ∉ A := by
    obtain ⟨v,hv,hw⟩ := unit (b s)
    exact freshPoint hr (dop _) v hv hw A h
  obtain ⟨u,inj,hu⟩ := selectDistinct (fun s z => ‖z‖ = 1 ∧ z ∈ D (b s)) fresh
  let R := ⋂ s, {t : ℝ | p (b s) + t • u s ∈ W (b s)}
  have ro : IsOpen R := isOpen_iInter_of_finite fun s =>
    (op _).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have mem : 0 ∈ R := mem_iInter.mpr fun s => by simp [hp]
  obtain ⟨a,ha,sub⟩ := Metric.isOpen_iff.mp ro 0 mem
  obtain ⟨t,ht,hta⟩ := exists_between ha
  have tr : t ∈ R := sub (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using hta)
  refine ⟨fun s => p (b s) + t • u s,fun s => -innerSL ℝ (u s),?_,fun s => mem_iInter.mp tr s⟩
  intro s w ne
  have cmp : ⟪u s,p (b w)⟫ ≤ ⟪u s,p (b s)⟫ := by
    by_cases e : b s = b w
    · rw [e]
    · exact le_of_lt (show ⟪u s,p (b w)⟫ < ⟪u s,p (b s)⟫ from mem_iInter₂.mp (hu s).2 _ e)
  have sq := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ne)))
  rw [norm_sub_sq_real,(hu s).1,(hu w).1] at sq
  change -⟪u s,p (b s) + t • u s⟫ < -⟪u s,p (b w) + t • u w⟫
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,(hu s).1]
  exact neg_lt_neg (add_lt_add_of_le_of_lt cmp (mul_lt_mul_of_pos_left (by linarith) ht))

/-- Represent maximal words by intersections of tags. Each tag may
serve many words and need not itself belong to the code. A nonface is
excluded by a strict affine inequality on the hull. -/
lemma tagBound {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (hr : 2 ≤ r) (T : Fin (r+1) → Finset (Fin n))
    (cover : ∀ M, Maximal (· ∈ C) M → ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j)
    (safe : ∀ s : Finset (Fin n), (∃ M ∈ C, s ⊆ M) →
      (∀ i ∉ s, ∃ j, s ⊆ T j ∧ i ∉ T j) → s ∈ C) :
    RealizableIn C r := by
  classical
  let E := EuclideanSpace ℝ (Fin r)
  let F := {M : Finset (Fin n) // Maximal (· ∈ C) M}
  let S (M : F) := Finset.univ.filter fun j => M.val ⊆ T j
  let D (a : Finset (Fin n)) := Finset.univ.filter fun j => ¬ a ⊆ T j
  have smem (M : F) (j) : j ∈ S M ↔ M.val ⊆ T j := by simp [S]
  have dmem (a) (j) : j ∈ D a ↔ ¬ a ⊆ T j := by simp [D]
  have pos (M : F) : 0 < ((S M).card : ℝ) := by
    obtain ⟨i,hi⟩ : ∃ i, i ∉ M.val := by
      by_contra! all
      exact nf (Finset.eq_univ_of_forall all ▸ M.property.1)
    obtain ⟨j,hj,_⟩ := cover _ M.property i hi
    exact_mod_cast Finset.card_pos.mpr (show (S M).Nonempty from ⟨j,(smem _ _).mpr hj⟩)
  let P : Fin (r+1) → E →L[ℝ] ℝ :=
    Fin.cases (-(∑ i : Fin r, EuclideanSpace.proj i)) (fun i => EuclideanSpace.proj i)
  let a (j : Fin (r+1)) : ℝ := if j = 0 then 1 else 0
  let L (j : Fin (r+1)) (z : E) := P j z + a j
  let v (M : F) (j : Fin (r+1)) : ℝ := if j ∈ S M then ((S M).card : ℝ)⁻¹ else 0
  let p (M : F) : E := (EuclideanSpace.equiv (Fin r) ℝ).symm (fun i => v M i.succ)
  have val (M : F) (j) : L j (p M) = v M j := by
    induction j using Fin.cases with
    | zero =>
      have one : ∑ j, v M j = 1 := by
        simp [v,(pos M).ne']
      rw [Fin.sum_univ_succ] at one
      change -(∑ i : Fin r, EuclideanSpace.proj i) (p M) + 1 = v M 0
      rw [sum_apply]
      change -(∑ i : Fin r, v M i.succ) + 1 = _
      linarith
    | succ i =>
      unfold L a
      rw [if_neg (Fin.succ_ne_zero _),add_zero]
      simp only [P,Fin.cases_succ]
      rfl
  let U (s : Finset (Fin n)) := ∑ j ∈ D s, P j
  let b (s : Finset (Fin n)) := ∑ j ∈ D s, a j
  have mass (s) (z : E) : U s z + b s = ∑ j ∈ D s, L j z := by
    simp only [U,b,L,sum_apply,Finset.sum_add_distrib]
  let m : ℝ := (r : ℝ) + 1
  have mp : 0 < m := by unfold m; positivity
  let c := (m⁻¹ / 2) / m
  have cp : 0 < c := by unfold c; positivity
  have surplus (M : F) (s : Finset (Fin n)) (h : ¬ s ⊆ M.val) :
      m⁻¹ ≤ U s (p M) + b s := by
    obtain ⟨i,hi,im⟩ : ∃ i ∈ s, i ∉ M.val := by
      by_contra! sub
      exact h sub
    obtain ⟨j,mj,ij⟩ := cover _ M.property i im
    have jd : j ∈ D s := (dmem _ _).mpr fun sub => ij (sub hi)
    have upper : ((S M).card : ℝ) ≤ m := by
      unfold m
      exact_mod_cast (by simpa using (S M).card_le_univ : (S M).card ≤ r+1)
    rw [mass]
    calc
      _ ≤ ((S M).card : ℝ)⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le (pos M) upper
      _ = L j (p M) := by rw [val]; simp [v,(smem _ _).mpr mj]
      _ ≤ _ := Finset.single_le_sum (f := fun k => L k (p M)) (fun k _ => by rw [val]; unfold v; split <;> positivity) jd
  have ex (M : F) : ∃ f : E →L[ℝ] ℝ, ∀ N : F, M ≠ N → f (p N) < f (p M) := by
    refine ⟨-U M.val,fun N ne => ?_⟩
    have sub : ¬ M.val ⊆ N.val := fun h =>
      ne (Subtype.ext (Finset.Subset.antisymm h (M.property.2 N.property.1 h)))
    have zero : U M.val (p M) + b M.val = 0 := by
      rw [mass]
      exact Finset.sum_eq_zero fun j hj => by
        rw [val,show v M j = 0 from if_neg (fun h => (dmem _ _).mp hj ((smem _ _).mp h))]
    change -U M.val (p N) < -U M.val (p M)
    linarith [surplus N M.val sub,inv_pos.mpr mp]
  let face (s : Finset (Fin n)) := ∃ a ∈ C, s ⊆ a
  let G := ⋂ s, ⋂ (_ : ¬ face s), {z | m⁻¹/2 - b s < U s z}
  have gc : Convex ℝ G := convex_iInter fun s => convex_iInter fun _ =>
    convex_halfSpace_gt (U s).toLinearMap.isLinear _
  have go : IsOpen G := isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (U s).continuous
  let V (i : Fin n) := ⋂ j, ⋂ (_ : i ∉ T j), {z | P j z ≤ c - a j}
  have reg (i) : IsClosed (V i) ∧ Convex ℝ (V i) :=
    ⟨isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (P j).continuous continuous_const,
      convex_iInter fun j => convex_iInter fun _ => convex_halfSpace_le (P j).toLinearMap.isLinear _⟩
  let W (M : F) := G ∩ ⋂ j, ⋂ (_ : j ∉ S M), {z | P j z < c - a j}
  have op (M) : IsOpen (W M) := go.inter (isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (P j).continuous continuous_const)
  have hp (M) : p M ∈ W M := by
    refine ⟨mem_iInter₂.mpr fun s hs => ?_,mem_iInter₂.mpr fun j hj => ?_⟩
    · change m⁻¹/2 - b s < U s (p M)
      linarith [surplus M s (fun sub => hs ⟨_,M.property.1,sub⟩),inv_pos.mpr mp]
    · have eq := val M j
      unfold L v at eq
      rw [if_neg hj] at eq
      change P j (p M) < c - a j
      linarith
  have ext (s : C) : ∃ M : F, s.val ⊆ M.val := by
    obtain ⟨M,hm,hM⟩ := (Set.toFinite C).exists_le_maximal s.property
    exact ⟨⟨M,hM⟩,hm⟩
  choose l hl using ext
  obtain ⟨q,f,sep,hq⟩ := splitVertices hr p l ex W op hp
  refine exposedPatches he q f sep (fun s => W (l s)) (fun _ => op _) hq V reg ?_ ?_
  · intro s z hz i hi
    refine mem_iInter₂.mpr fun j hj => ?_
    exact le_of_lt (show P j z < c - a j from mem_iInter₂.mp hz.2 j
      (fun h => hj ((smem _ _).mp h (hl s hi))))
  · intro z hz s hs
    have inside : z ∈ G := convexHull_min (show range q ⊆ G by
      rintro _ ⟨w,rfl⟩; exact (hq w).1) gc hz
    apply safe
    · by_contra no
      have bad : m⁻¹/2 - b s < U s z := mem_iInter₂.mp inside s no
      have le : U s z + b s ≤ m⁻¹/2 := by
        rw [mass]
        calc
          _ ≤ ∑ _j ∈ D s, c := by
            apply Finset.sum_le_sum
            intro j hj
            obtain ⟨i,hi,hij⟩ : ∃ i ∈ s, i ∉ T j := by
              by_contra! h
              exact (dmem _ _).mp hj h
            exact le_sub_iff_add_le.mp (show P j z ≤ c - a j from
              mem_iInter₂.mp ((hs i).mpr hi) j hij)
          _ = ((D s).card : ℝ) * c := by simp
          _ ≤ m * c := by
            apply mul_le_mul_of_nonneg_right _ cp.le
            unfold m
            exact_mod_cast (by simpa using (D s).card_le_univ : (D s).card ≤ r+1)
          _ = m⁻¹ / 2 := by unfold c; field_simp
      linarith
    · intro i hi
      by_contra! bad
      apply hi
      refine (hs i).mp (mem_iInter₂.mpr fun j hj => ?_)
      obtain ⟨k,hk,kj⟩ : ∃ k ∈ s, k ∉ T j := by
        by_contra! all
        exact hj (bad j all)
      exact mem_iInter₂.mp ((hs k).mpr hk) j kj

-- Centered indicators suggested by @gearashi on the problem page.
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

/-- Add arbitrarily many words whose entire downward closures are allowed.
Use n−1 coordinates for score differences. At nonzero height all active
indices tie for the maximum. Any forbidden tie forces the old base. -/
lemma freeExtension {C B : Set (Finset (Fin (n+1)))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (free : ∀ a ∈ C, a ∉ B → ∀ b ⊆ a, b ∈ C) : RealizableIn C (d+n) := by
  classical
  obtain ⟨U,hu,geo⟩ := compactModel he h
  let E := EuclideanSpace ℝ (Fin d)
  let G := EuclideanSpace ℝ (Fin n)
  let X := E × G
  let P : Fin (n+1) → G →ₗ[ℝ] ℝ := Fin.cases 0 (fun j => (EuclideanSpace.proj j).toLinearMap)
  let L (i : Fin (n+1)) := (P i).comp (LinearMap.snd ℝ E G)
  let v (s : Finset (Fin (n+1))) (j : Fin (n+1)) : ℝ := if j ∈ s then 1 else 0
  let q (s : Finset (Fin (n+1))) : X :=
    (0,(EuclideanSpace.equiv (Fin n) ℝ).symm (fun j => v s j.succ - v s 0))
  have score (s i) : L i (q s) = v s i - v s 0 := by
    induction i using Fin.cases with
    | zero => change (0 : ℝ) = _; rw [sub_self]
    | succ j => rfl
  let A (i) := U i ×ˢ ({0} : Set G)
  let R (i : Fin (n+1)) := q '' {s | s ∈ C ∧ s ∉ B ∧ i ∈ s}
  let V (i) := convexHull ℝ (A i ∪ R i)
  have cv (i) : Convex ℝ (A i) := (geo i).2.prod (convex_singleton _)
  have cc (i) : IsClosed (V i) :=
    (compactPlus ((geo i).1.prod isCompact_singleton) (cv i)
      (Set.Finite.image q (Set.toFinite _))).isClosed
  have height (i z) (hz : z ∈ A i) (j) : L j z = 0 := by
    change P j z.2 = 0
    rw [show z.2 = 0 from hz.2,map_zero]
  have control (i) (a : Finset (Fin (n+1))) (bad : a ∉ C) :
      V i ⊆ {z | (∀ j, L j z ≤ L i z) ∧ ((∀ j ∈ a, L j z = L i z) → z ∈ A i)} := by
    apply convexHull_min
    · rintro z (hz|⟨s,⟨sc,sb,si⟩,rfl⟩)
      · exact ⟨fun j => le_of_eq ((height i z hz j).trans (height i z hz i).symm),fun _ => hz⟩
      · refine ⟨fun j => ?_,fun ties => ?_⟩
        · rw [score,score]
          simp only [v,if_pos si]
          split <;> linarith
        · apply False.elim (bad (free s sc sb a ?_))
          intro j hj
          have e := ties j hj
          rw [score,score,sub_left_inj] at e
          by_contra no
          simp [v,si,no] at e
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
      have ties (j) (_ : j ∈ (Finset.univ : Finset (Fin (n+1)))) :
          L j (x,0) = L i (x,0) := by change P j 0 = P i 0; simp
      exact ((control i _ nf hx).2 ties).1
    · exact fun hx => subset_convexHull ℝ _ (Or.inl ⟨hx,rfl⟩)
  let e : EuclideanSpace ℝ (Fin (d+n)) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,E,G,finrank_prod])
  refine ⟨fun i => e ⁻¹' V i,?_,fun i =>
    ⟨(cc i).preimage e.toLinearMap.continuous_of_finiteDimensional,
      (convex_convexHull ℝ _).linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    by_cases hb : a ∈ B
    · obtain ⟨x,hx⟩ := (hu a).mp hb
      exact ⟨e.symm (x,0),fun i => by rw [mem_preimage,e.apply_symm_apply,old,hx]⟩
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => hb (eq ▸ he))
    refine ⟨e.symm (q a),fun i => ?_⟩
    rw [mem_preimage,e.apply_symm_apply]
    constructor
    · intro hi
      have le := (control i _ nf hi).1 j
      rw [score,score] at le
      by_contra no
      norm_num [v,no,hj] at le
    · exact fun hi => subset_convexHull ℝ _ (Or.inr ⟨a,⟨ha,hb,hi⟩,rfl⟩)
  · rintro ⟨x,hx⟩
    let z := e x
    change ∀ i, z ∈ V i ↔ i ∈ a at hx
    by_contra bad
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => bad (eq ▸ sub he))
    have ties (j) (hj : j ∈ a) : L j z = L i z :=
      le_antisymm ((control i a bad ((hx i).mpr hi)).1 j)
        ((control j a bad ((hx j).mpr hj)).1 i)
    have z0 : z.2 = 0 := ((control i a bad ((hx i).mpr hi)).2 ties).2
    have eq : (z.1,(0 : G)) = z := Prod.ext rfl z0.symm
    exact bad (sub ((hu a).mpr ⟨z.1,fun j => by rw [← old,eq,hx]⟩))

/-- Select the maximal words that have a missing subset and pad the
selection by one maximal word when it would otherwise be empty. The
other maximal words and their subsets can all be attached at once. -/
lemma fewCritical {C : Set (Finset (Fin (n+1)))} (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (hi : ∀ s : Finset (Fin (n+1)), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C)
    (H : Finset (Finset (Fin (n+1)))) (hne : H.Nonempty)
    (hm : ∀ M ∈ H, Maximal (· ∈ C) M)
    (rest : ∀ M, Maximal (· ∈ C) M → M ∉ H → ∀ a ⊆ M, a ∈ C)
    (hd : 2 ≤ d) (card : H.card ≤ d+1) : RealizableIn C (d+n) := by
  let B := {s ∈ C | ∃ M ∈ H, s ⊆ M}
  have sub : B ⊆ C := fun _ hb => hb.1
  obtain ⟨M,hM⟩ := hne
  have be : ∅ ∈ B := ⟨he,M,hM,Finset.empty_subset _⟩
  have mem (N) (hn : N ∈ H) : N ∈ B := ⟨(hm N hn).1,N,hn,Finset.Subset.refl _⟩
  have spec (N) : N ∈ H ↔ Maximal (· ∈ B) N := by
    constructor
    · intro hn
      exact ⟨mem N hn,fun _ hb le => (hm N hn).2 (sub hb) le⟩
    · intro hn
      obtain ⟨T,ht,nt⟩ := hn.1.2
      rwa [Finset.Subset.antisymm nt (hn.2 (mem T ht) nt)]
  have complete (s : Finset (Fin (n+1))) (ne : s ≠ Finset.univ)
      (omitOne : ∀ i ∉ s, ∃ N, Maximal (· ∈ B) N ∧ s ⊆ N ∧ i ∉ N) : s ∈ B := by
    obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
      by_contra! all; exact ne (Finset.eq_univ_of_forall all)
    obtain ⟨N,hN,sn,_⟩ := omitOne j hj
    refine ⟨hi s ne ?_,N,(spec _).mpr hN,sn⟩
    intro i hh
    obtain ⟨T,ht,st,it⟩ := omitOne i hh
    exact ⟨T,hm _ ((spec T).mpr ht),st,it⟩
  have base := maxBound be (fun h => nf (sub h)) H spec complete hd card
  apply freeExtension be nf sub base
  intro a ha notB t ta
  obtain ⟨N,an,hN⟩ := (Set.toFinite C).exists_le_maximal ha
  exact rest N hN (fun h => notB ⟨ha,N,h,an⟩) t (Finset.Subset.trans ta an)

lemma room (m : ℕ) (hm : 5 ≤ m) : m+4 ≤ m.choose (m/2) := by
  apply le_trans _ (Nat.choose_le_middle 2 m)
  rw [Nat.choose_two_right]
  have le : 2 * (m+4) ≤ m * (m-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 5+k-1 = 4+k by omega]
    nlinarith
  omega

/-- Apply a combinatorial certificate to any code with the given
maximal words and containing all their nonempty-family intersections. -/
lemma fromCertificate (m w : ℕ) (big : m+4 ≤ w)
    (C : Set (Finset (Fin (m+1)))) (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (F : Finset (Finset (Fin (m+1)))) (hm : ∀ M, M ∈ F ↔ Maximal (· ∈ C) M)
    (complete : ∀ s : Finset (Fin (m+1)), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C)
    (cert : (∃ H ⊆ F, H.Nonempty ∧ H.card ≤ w - m ∧
      ∀ M ∈ F, M ∉ H → ∀ i ∈ M, ∃ N ∈ F, M.erase i ⊆ N ∧ i ∉ N) ∨
    (∃ T : Fin w → Finset (Fin (m+1)),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N)) : ∃ d < w, RealizableIn C d := by
  obtain _ | r := w
  · omega
  refine ⟨r,Nat.lt_succ_self _,?_⟩
  have prop (s M : Finset (Fin (m+1))) (hM : M ∈ C) (sm : s ⊆ M) : s ≠ Finset.univ :=
    fun e => nf ((Finset.eq_univ_of_forall fun i =>
      sm (show i ∈ s by rw [e]; exact Finset.mem_univ _)) ▸ hM)
  rcases cert with ⟨H,hf,ne,card,rest⟩|⟨T,cover,stable⟩
  · rw [show r = (r-m)+m by omega]
    apply fewCritical (n := m) (d := r-m) he nf complete H ne
      (fun M hM => (hm M).mp (hf hM)) _ (by omega) (by omega)
    intro M hM out s sm
    apply complete s (prop s M hM.1 sm)
    intro i hi
    by_cases im : i ∈ M
    · obtain ⟨N,hn,sub,ino⟩ := rest M ((hm M).mpr hM) out i im
      exact ⟨N,(hm _).mp hn,fun j hj =>
        sub (Finset.mem_erase.mpr ⟨fun e => hi (e ▸ hj),sm hj⟩),ino⟩
    · exact ⟨M,hM,sm,im⟩
  · apply tagBound (r := r) he nf (by omega) T (fun M hM => cover M ((hm M).mpr hM))
    rintro s ⟨a,ha,sa⟩ tags
    obtain ⟨M,am,hM⟩ := (Set.toFinite C).exists_le_maximal ha
    apply complete s (prop s a ha sa)
    intro i hi
    obtain ⟨j,sj,ij⟩ := tags i hi
    obtain ⟨N,hn,sub,ino⟩ := stable M ((hm M).mpr hM) j i
      (fun h => ij (Finset.mem_inter.mp h).2)
    exact ⟨N,(hm _).mp hn,fun k hk => sub (Finset.mem_inter.mpr ⟨am (sa hk),sj hk⟩),ino⟩


/-- Pure antichain problem on six or at least nine letters. Either
select a few words outside which every ridge has another extension,
or share coordinates using sets whose traces are maximal intersections. -/
def H1 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → m ≠ 6 → m ≠ 7 → ∀ F : Finset (Finset (Fin (m+1))),
    IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) → m.choose (m/2) < F.card →
    (∃ H ⊆ F, H.Nonempty ∧ H.card ≤ m.choose (m/2) - m ∧
      ∀ M ∈ F, M ∉ H → ∀ i ∈ M, ∃ N ∈ F, M.erase i ⊆ N ∧ i ∉ N) ∨
    (∃ T : Fin (m.choose (m/2)) → Finset (Fin (m+1)),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N)

/-- Only the exceptional antichains on seven and eight letters.
No original realization is needed for this construction problem. -/
def H2 : Prop :=
  ∀ (m : ℕ), (m = 6 ∨ m = 7) → ∀ C : Set (Finset (Fin (m+1))),
    ∅ ∈ C → Finset.univ ∉ C →
    (∀ s : Finset (Fin (m+1)), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C) →
    ∀ F : Finset (Finset (Fin (m+1))), (∀ M, M ∈ F ↔ Maximal (· ∈ C) M) →
    m.choose (m/2) < F.card →
    ¬ ((∃ H ⊆ F, H.Nonempty ∧ H.card ≤ m.choose (m/2) - m ∧
      ∀ M ∈ F, M ∉ H → ∀ i ∈ M, ∃ N ∈ F, M.erase i ⊆ N ∧ i ∉ N) ∨
    (∃ T : Fin (m.choose (m/2)) → Finset (Fin (m+1)),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N)) →
    ∃ d < m.choose (m/2), RealizableIn C d

end CompleteCodes

section
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403950
-- Credit: @iKzN with OpenAI Codex
-- Source: R. Amzi Jeffs, arXiv:2111.01010, Conjecture 6.2 (closed case).
-- The antichain question is due to @PythonProgrammer77, PR #401068.

-- Source: https://github.com/PythonProgrammer77/open-math-agents/tree/af5f06905374723805e6af2be8052a74084fc1a0/research/closed-dimension-many
-- Source: https://github.com/PythonProgrammer77/open-math-agents/tree/bfc45b8bd825770491a81c877455462a6ba0499d/research/closed-dimension-six
-- The selection of extension sets and its savings criterion are adapted
-- from those notes. We count *all* private deletions by Ahlswede-Zhang.

/-!
Write f = |F|, b = number of marked words, k = total number of
private deletions, W = choose(m, m/2). H1 charges the complement of
each word and the complements of ALL its private deletions in the
Ahlswede-Zhang identity. The resulting 2f + b + k ≤ 4W implies
f + b ≤ 2W. Hence f ≥ W + m forces the first alternative directly.

In the remaining strip H2 is a finite selection problem. Each new
tag costs one slot and each word realized as the intersection
of two selected sets releases one. We retain all other words.
-/

open Finset
namespace OtherSizes

/-- Count a word once for being marked and again for every private deletion. -/
def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin (m+1)))),
    let priv := fun M : Finset (Fin (m+1)) =>
      M.filter fun i => ∀ N ∈ F, M.erase i ⊆ N → N = M
    let B := F.filter fun M => (priv M).Nonempty
    IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) → 1 < F.card →
    2 * F.card + B.card + (∑ M ∈ F, (priv M).card) ≤ 4 * m.choose (m/2)

/-- Buy a collection of tags and recover a slot for every shared word. -/
def H2 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → m ≠ 6 → m ≠ 7 → ∀ F : Finset (Finset (Fin (m+1))),
    let priv := fun M : Finset (Fin (m+1)) =>
      M.filter fun i => ∀ N ∈ F, M.erase i ⊆ N → N = M
    let B := F.filter fun M => (priv M).Nonempty
    let w := m.choose (m/2)
    IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) →
    w < F.card → F.card < w + m → w < B.card + m →
    2 * F.card + B.card + (∑ M ∈ F, (priv M).card) ≤ 4*w →
    ∃ U : Finset (Finset (Fin (m+1))),
      (∀ T ∈ U, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
      F.card + U.card ≤ w + (F.filter fun M => ∃ A ∈ U, ∃ D ∈ U, A ∩ D = M).card

lemma spend {m w : ℕ} (F U : Finset (Finset (Fin (m+1))))
    (ok : ∀ T ∈ U, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T)
    (save : F.card + U.card ≤ w + (F.filter fun M => ∃ A ∈ U, ∃ D ∈ U, A ∩ D = M).card) :
    ∃ T : Fin w → Finset (Fin (m+1)),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N := by
  let shared := F.filter fun M => ∃ A ∈ U, ∃ D ∈ U, A ∩ D = M
  change F.card + U.card ≤ w + shared.card at save
  let V := U ∪ (F \ shared)
  have size : V.card ≤ w := by
    have sub : shared ⊆ F := filter_subset _ _
    have c := card_union_le U (F \ shared)
    rw [card_sdiff_of_subset sub] at c
    have := card_le_card sub
    unfold V
    omega
  let T (j : Fin w) : Finset (Fin (m+1)) :=
    if h : j.val < V.card then (V.equivFin.symm ⟨j.val,h⟩).val else univ
  have listed (A) (ha : A ∈ V) : ∃ j, T j = A := by
    let a : V := ⟨A,ha⟩
    let k := V.equivFin a
    refine ⟨⟨k.val,lt_of_lt_of_le k.isLt size⟩,?_⟩
    change (if h : k.val < V.card then (V.equivFin.symm ⟨k.val,h⟩).val else univ) = A
    rw [dif_pos k.isLt]
    exact congrArg Subtype.val (V.equivFin.symm_apply_apply a)
  have safe (j) : ∀ M ∈ F, ∃ N ∈ F, M ∩ T j ⊆ N ∧ N ⊆ T j := by
    unfold T
    split
    · rename_i h
      have inside := (V.equivFin.symm ⟨j.val,h⟩).property
      rcases mem_union.mp inside with hU|hF
      · exact ok _ hU
      · exact fun _ _ => ⟨_,(mem_sdiff.mp hF).1,inter_subset_right,Subset.rfl⟩
    exact fun M hm => ⟨M,hm,inter_subset_left,subset_univ _⟩
  refine ⟨T,?_,?_⟩
  · intro M hm i hi
    by_cases h : M ∈ shared
    · obtain ⟨A,ha,B,hb,eq⟩ := (mem_filter.mp h).2
      subst M
      by_cases ia : i ∈ A
      · obtain ⟨j,hj⟩ := listed B (mem_union_left _ hb)
        exact ⟨j,hj.symm ▸ inter_subset_right,hj.symm ▸ (fun ib => hi (mem_inter.mpr ⟨ia,ib⟩))⟩
      obtain ⟨j,hj⟩ := listed A (mem_union_left _ ha)
      exact ⟨j,hj.symm ▸ inter_subset_left,hj.symm ▸ ia⟩
    obtain ⟨j,hj⟩ := listed M (mem_union_right _ (mem_sdiff.mpr ⟨hm,h⟩))
    exact ⟨j,hj.ge,hj.symm ▸ hi⟩
  intro M hm j i hi
  by_cases im : i ∈ M
  · obtain ⟨N,hn,sub,nt⟩ := safe j M hm
    exact ⟨N,hn,sub,fun ino => hi (mem_inter.mpr ⟨im,nt ino⟩)⟩
  exact ⟨M,hm,inter_subset_left,im⟩

theorem main : H1 → H2 → CompleteCodes.H1 := by
  intro count compress m hm h6 h7 F ac many
  have room := CompleteCodes.room m hm
  let priv := fun M : Finset (Fin (m+1)) =>
    M.filter fun i => ∀ N ∈ F, M.erase i ⊆ N → N = M
  let B := F.filter fun M => (priv M).Nonempty
  let W := m.choose (m/2)
  change W < F.card at many
  change m + 4 ≤ W at room
  have sub : B ⊆ F := filter_subset _ _
  by_cases small : B.card ≤ W-m
  · left
    obtain ⟨H,hs,hn,hc,contain⟩ :
        ∃ H ⊆ F, H.Nonempty ∧ H.card ≤ W-m ∧ B ⊆ H := by
      by_cases ne : B.Nonempty
      · exact ⟨_,sub,ne,small,Subset.rfl⟩
      obtain ⟨M,hm'⟩ := card_pos.mp (by omega : 0 < F.card)
      exact ⟨{M}, singleton_subset_iff.mpr hm',singleton_nonempty _,by rw [card_singleton]; omega,
        fun N h => (ne ⟨N,h⟩).elim⟩
    refine ⟨H,hs,hn,hc,?_⟩
    intro M hM out i im
    by_contra! h
    apply out
    apply contain
    refine mem_filter.mpr ⟨hM,i,mem_filter.mpr ⟨im,?_⟩⟩
    intro N hN subN
    by_contra diff
    have ino := h N hN subN
    apply ac hM hN (Ne.symm diff)
    intro k hk
    by_cases ki : k = i
    · exact ki.symm ▸ ino
    exact subN (mem_erase.mpr ⟨ki,hk⟩)
  right
  have bounds := count m F ac (by omega)
  change 2*F.card + B.card + (∑ M ∈ F, (priv M).card) ≤ 4*W at bounds
  have b : B.card ≤ ∑ M ∈ F, (priv M).card := by
    calc
      _ = ∑ _M ∈ B, 1 := by simp
      _ ≤ ∑ M ∈ B, (priv M).card :=
        sum_le_sum fun M hM => card_pos.mpr (mem_filter.mp hM).2
      _ ≤ _ := sum_le_sum_of_subset sub
  have narrow : 2*F.card + B.card + B.card ≤ 4*W :=
    (Nat.add_le_add_left b _).trans bounds
  obtain ⟨U,ok,save⟩ := compress m hm h6 h7 F ac many
    (by change F.card < W + m; omega) (by change W < B.card + m; omega) bounds
  exact spend F U ok save

end OtherSizes

end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad1e1492714da9cb7183891daebd41b383c3c15b/proofs/neural-code-max-closed-dimension-grows.R1.H1.R2.H1.R1.H1.lean
-- Credit: @iKzN with OpenAI Codex
-- The single-deletion Bollobás bound was used by @PythonProgrammer77,
-- https://github.com/PythonProgrammer77/open-math-agents/tree/af5f06905374723805e6af2be8052a74084fc1a0/research/closed-dimension-many
-- Here we count every private deletion using Mathlib's Ahlswede-Zhang identity.
-- The complement of a member with t missing letters has mass 1/choose(n,t).
-- Each private deletion contributes t/((t+1) choose(n,t+1)) separately.

open Finset OtherSizes

namespace DeletionCost

abbrev Word (m : ℕ) := Finset (Fin (m+1))

/-- Each deletion counted here belongs to just one member of F. -/
def priv {m : ℕ} (F : Finset (Word m)) (M : Word m) :=
  M.filter fun i => ∀ N ∈ F, M.erase i ⊆ N → N = M

def marked {m : ℕ} (F : Finset (Word m)) :=
  F.filter fun M => (priv F M).Nonempty


private lemma half_bound (m t : ℕ) :
    (m+1).choose t ≤ 2*m.choose (m/2) := by
  cases t with
  | zero =>
    rw [Nat.choose_zero_right]
    have := Nat.choose_pos (show m/2 ≤ m by omega)
    omega
  | succ k =>
    rw [Nat.choose_succ_succ']
    have := Nat.choose_le_middle k m
    have := Nat.choose_le_middle (k+1) m
    omega

private lemma cost (m t p : ℕ) (ht : 0 < t) (htm : t ≤ m) :
    (2:ℚ) + (if 0 < p then 1 else 0) + p ≤
    4 * (m.choose (m/2):ℚ) * (1 / ((m+1).choose t:ℚ) +
      (p:ℚ) * ((t:ℚ) / (((t:ℚ)+1)*((m+1).choose (t+1):ℚ)))) := by
  set W := (m.choose (m/2):ℚ)
  set A := ((m+1).choose t:ℚ)
  set B := ((m+1).choose (t+1):ℚ)
  set C := (m.choose t:ℚ)
  have a : 0 < A := by unfold A; exact_mod_cast Nat.choose_pos (by omega : t ≤ m+1)
  have b : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos (by omega : t+1 ≤ m+1)
  have c : 0 < C := by unfold C; exact_mod_cast Nat.choose_pos htm
  have ha : A ≤ 2*W := by unfold A W; exact_mod_cast half_bound m t
  have hb : B ≤ 2*W := by unfold B W; exact_mod_cast half_bound m (t+1)
  have hc : C ≤ W := by unfold C W; exact_mod_cast Nat.choose_le_middle t m
  have et : (1:ℚ) ≤ t := by exact_mod_cast ht
  cases p with
  | zero =>
    simp only [lt_self_iff_false, if_false, Nat.cast_zero, zero_mul, add_zero]
    rw [← mul_div_assoc, le_div_iff₀ a]
    linarith
  | succ k =>
    have e : C * ((m:ℚ)+1) = A*((m:ℚ)+1-t) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq m t)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show t ≤ m+1 by omega)] at h
      push_cast at h
      exact h
    have f : ((m:ℚ)+1)*C = B*((t:ℚ)+1) := by
      unfold B C
      exact_mod_cast Nat.add_one_mul_choose_eq m t
    have total : 1 / A + t / (((t:ℚ)+1)*B) = 1 / C := by
      have key : ((t:ℚ)+1)*B = C*(m+1) := by linarith
      rw [key]
      field_simp
      linarith
    have first : 4 ≤ 4 * W * (1 / A + t / (((t:ℚ)+1)*B)) := by
      rw [total, ← mul_div_assoc, le_div_iff₀ c]
      linarith
    have more : 1 ≤ 4 * W * (t / (((t:ℚ)+1)*B)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    rw [if_pos (Nat.succ_pos k), Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left more (Nat.cast_nonneg (α:=ℚ) k)]

variable {m : ℕ} (F : Finset (Word m))

private def faces (M : Word m) := insert M ((priv F M).image M.erase)

private lemma owner (ac : IsAntichain (· ⊆ ·) (F : Set (Word m)))
    {M S : Word m} (hm : M ∈ F) (hs : S ∈ faces F M) :
    S ⊆ M ∧ ∀ N ∈ F, S ⊆ N → N = M := by
  rcases mem_insert.mp hs with eq|e
  · subst S
    refine ⟨Subset.rfl,fun N hn sub => ?_⟩
    by_contra h
    exact ac hm hn (Ne.symm h) sub
  obtain ⟨i,hi,rfl⟩ := mem_image.mp e
  exact ⟨erase_subset _ _,(mem_filter.mp hi).2⟩

private def dual := F.image (fun M => Mᶜ)

private noncomputable def fee (S : Word m) : ℚ :=
  ((truncatedInf (dual F) Sᶜ).card:ℚ) /
  (((Sᶜ).card:ℚ) * ((m+1).choose (Sᶜ).card:ℚ))

private lemma fee_eq (ac : IsAntichain (· ⊆ ·) (F : Set (Word m)))
    {M S : Word m} (hm : M ∈ F) (hs : S ∈ faces F M) :
    fee F S = ((Mᶜ).card:ℚ) / (((Sᶜ).card:ℚ) * ((m+1).choose (Sᶜ).card:ℚ)) := by
  obtain ⟨sm,uniq⟩ := owner F ac hm hs
  have ok : Mᶜ ∈ dual F := mem_image_of_mem _ hm
  have inc : Mᶜ ≤ Sᶜ := compl_subset_compl.mpr sm
  have hit : Sᶜ ∈ upperClosure (dual F : Set (Word m)) := ⟨Mᶜ,ok,inc⟩
  have one : {N ∈ dual F | N ≤ Sᶜ} = {Mᶜ} := by
    ext N
    rw [mem_filter,mem_singleton]
    refine ⟨?_,by rintro rfl; exact ⟨ok,inc⟩⟩
    rintro ⟨hin,hle⟩
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hin
    rw [uniq L hl (compl_subset_compl.mp hle)]
  unfold fee
  have eq : truncatedInf (dual F) Sᶜ = Mᶜ := by
    rw [truncatedInf_of_mem hit]
    simp only [one, inf'_singleton, id_eq]
  rw [eq]

private lemma local_bill (ac : IsAntichain (· ⊆ ·) (F : Set (Word m)))
    (proper : ∀ M ∈ F, M ≠ ∅ ∧ M ≠ univ) (M : Word m) (hm : M ∈ F) :
    (2:ℚ) + (if (priv F M).Nonempty then 1 else 0) + (priv F M).card ≤
      4 * (m.choose (m/2):ℚ) * ∑ S ∈ faces F M, fee F S := by
  have t : 0 < (Mᶜ).card := card_pos.mpr
    (nonempty_iff_ne_empty.mpr (by simpa using (proper M hm).2))
  have small : (Mᶜ).card ≤ m := by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr (proper M hm).1)
    rw [card_compl,Fintype.card_fin]
    omega
  have fresh : M ∉ (priv F M).image M.erase := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have hx := (mem_filter.mp hi).1
    exact (notMem_erase i M) (he.symm ▸ hx)
  have inj : Set.InjOn M.erase (priv F M : Set (Fin (m+1))) :=
    (erase_injOn M).mono (show (priv F M : Set (Fin (m+1))) ⊆ M from fun _ h => (mem_filter.mp h).1)
  have fee0 := fee_eq F ac hm (show M ∈ faces F M from mem_insert_self _ _)
  have fees : ∑ i ∈ priv F M, fee F (M.erase i) =
      ((priv F M).card:ℚ) *
      (((Mᶜ).card:ℚ) / ((((Mᶜ).card:ℚ)+1)*((m+1).choose ((Mᶜ).card+1):ℚ))) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    have hs : M.erase i ∈ faces F M := mem_insert_of_mem (mem_image_of_mem _ hi)
    have ne : i ∉ Mᶜ := by simpa using (mem_filter.mp hi).1
    rw [fee_eq F ac hm hs, compl_erase, card_insert_of_notMem ne, Nat.cast_add, Nat.cast_one]
  have pos : ((Mᶜ).card:ℚ) ≠ 0 := by exact_mod_cast t.ne'
  rw [faces,sum_insert fresh,sum_image inj,fees,fee0, ← div_div, div_self pos]
  simpa only [card_pos] using cost m (Mᶜ).card (priv F M).card t small

end DeletionCost

open DeletionCost AhlswedeZhang

theorem countDeletions : OtherSizes.H1 := by
  intro m F _priv _B ac many
  have proper : ∀ M ∈ F, M ≠ ∅ ∧ M ≠ univ := by
    intro M hm
    have pair : ∃ N ∈ F, N ≠ M := by
      by_contra! h
      have sub : F ⊆ {M} := fun N hn => mem_singleton.mpr (h N hn)
      have := card_le_card sub
      rw [card_singleton] at this
      omega
    obtain ⟨N,hn,ne⟩ := pair
    constructor
    · rintro rfl
      exact ac hm hn (Ne.symm ne) (empty_subset _)
    · rintro rfl
      exact ac hn hm ne (subset_univ _)
  have non : (dual F).Nonempty :=
    (card_pos.mp (by omega : 0 < F.card)).image _
  have no : ∅ ∉ dual F := by
    intro he
    obtain ⟨M,hm,h⟩ := mem_image.mp he
    exact (proper M hm).2 (by simpa using h)
  have dis : (F : Set (Word m)).PairwiseDisjoint (faces F) := by
    intro M hm N hn ne
    apply disjoint_left.mpr
    intro S hM hN
    exact ne ((owner F ac hn hN).2 M hm (owner F ac hm hM).1)
  have total : (∑ M ∈ F, ∑ S ∈ faces F M, fee F S) ≤ 1 := by
    rw [← sum_biUnion dis]
    refine (sum_le_univ_sum_of_nonneg fun S => ?_).trans_eq ?_
    · unfold fee
      positivity
    let h := infSum_eq_one non no
    unfold infSum at h
    rw [Fintype.card_fin] at h
    rw [← h]
    let flip : Word m ≃ Word m := ⟨compl,compl,compl_compl,compl_compl⟩
    exact Fintype.sum_equiv flip _ _ (fun S => rfl)
  have c := sum_le_sum (local_bill F ac proper)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul] at c
  have e := c.trans (mul_le_mul_of_nonneg_left total (by positivity))
  rw [mul_one,mul_comm (F.card:ℚ)] at e
  change 2*F.card + (marked F).card + (∑ M ∈ F, (priv F M).card) ≤ 4*m.choose (m/2)
  unfold marked
  exact_mod_cast e

end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad1e1492714da9cb7183891daebd41b383c3c15b/proofs/neural-code-max-closed-dimension-grows.R1.H1.R2.H1.R1.H2.lean
-- Credit: @sashaMSU
-- Source: https://arxiv.org/abs/2111.01010
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403950
-- The selection argument and the one-swap charging scheme are adapted
-- from @PythonProgrammer77, building on the reduction by @iKzN.
-- Source: https://github.com/PythonProgrammer77/open-math-agents/tree/af5f06905374723805e6af2be8052a74084fc1a0/research/closed-dimension-many
-- Source: https://github.com/PythonProgrammer77/open-math-agents/tree/bfc45b8bd825770491a81c877455462a6ba0499d/research/closed-dimension-six

/-!
## Selecting tags from an antichain

Write n = m + 1 and W = choose(m, m/2). We use only the assumptions
|F| > W and |B| + m > W on the sizes of the antichain and its marked part.

For n ≥ 9, choose one private letter j per marked word M. Group by j and
r = |M| - 1. In a class H, a tag comes from a set of r+1 letters other than j
whose r-subsets all occur as M minus j. Dropping one of five colors of tags
gives the desired saving if H has many words and few outgoing swaps
(compress_class). The edge expansion estimate (johnson_bound) is proved by
averaging over permutations. The Ahlswede–Zhang identity reserves mass
for each marked word and its chosen deletion. Charge outgoing swaps to
the remaining boundary edges to force a large central class with small
boundary (ledger_nat, large_class, class_cost). The numerical estimates
room and affordable finish this case, including n = 9 and n = 10.

For n = 6, maximize a family mask over relabelings. A certified search
bounds both the number of words and the number that can still have a
private deletion. The search leaves fifteen possible families. Each has
a direct witness for the two-tag intersection condition (finals_ok).
-/

namespace PrivateTags
open Finset
variable {n : ℕ}

def layers (j : Fin n) (r : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun M => j ∈ M ∧ M.card = r+1

def marked (B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (j : Fin n) (r : ℕ) :=
  B.filter fun M => lab M = j ∧ M.card = r+1

def outgoing (j : Fin n) (r : ℕ) (H : Finset (Finset (Fin n))) :=
  (H ×ˢ (layers j r \ H)).filter fun e => (e.1 \ e.2).card = 1

def freeFaces (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n) :=
  univ.filter fun T => (∃ M ∈ F, T ⊆ M) ∧ T ∉ F ∧ (∀ M ∈ B, T ≠ M.erase (lab M))

def labelsOk (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n) : Prop :=
  B ⊆ F ∧ ∀ M ∈ B, lab M ∈ M ∧ ∀ N ∈ F, M.erase (lab M) ⊆ N → N = M

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {U : Finset (Finset (Fin n))} {M : Finset (Fin n)}

/-- Color a tag by the sum of its labels modulo five. -/
def hue (T : Finset (Fin n)) : Fin 5 :=
  ⟨(∑ i ∈ T, i.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Count the choices of an omitted color that leave at least two tags through M. -/
def scores (U : Finset (Finset (Fin n))) (M : Finset (Fin n)) : ℕ :=
  ((univ : Finset (Fin 5)).filter fun c =>
    1 < ((U.filter fun T => hue T ≠ c).filter fun T => M ⊆ T).card).card

private theorem scores_eq (U : Finset (Finset (Fin n))) (M : Finset (Fin n)) :
    scores U M = ((univ : Finset (Fin 5)).filter fun c =>
      1 < ((U.filter fun T => M ⊆ T).filter fun T => hue T ≠ c).card).card := by
  unfold scores
  apply congrArg Finset.card
  apply filter_congr
  intro c _
  rw [filter_filter, filter_filter]
  simp only [and_comm]

/-- Omitting either of two prescribed colors can spoil the pair, but at least
three choices preserve it. -/
theorem scores_two (hg : 2 ≤ (U.filter fun T => M ⊆ T).card) :
    3 ≤ scores U M := by
  rw [scores_eq]
  obtain ⟨A, hA, B, hB, hne⟩ := Finset.one_lt_card.mp hg
  refine le_trans (b := ({hue A, hue B}ᶜ : Finset (Fin 5)).card) ?_ (card_le_card ?_)
  · rw [card_compl, Fintype.card_fin]
    have h := card_insert_le (hue A) ({hue B} : Finset (Fin 5))
    rw [card_singleton] at h
    omega
  · intro c hc
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hc
    exact mem_filter.mpr ⟨mem_univ _, Finset.one_lt_card.mpr
      ⟨A, mem_filter.mpr ⟨hA, Ne.symm hc.1⟩, B, mem_filter.mpr ⟨hB, Ne.symm hc.2⟩, hne⟩⟩

/-- Two distinct failed choices would cover all incident tags by two singletons. -/
theorem scores_three (hg : 3 ≤ (U.filter fun T => M ⊆ T).card) :
    4 ≤ scores U M := by
  rw [scores_eq]
  let P := U.filter fun T => M ⊆ T
  let R (c : Fin 5) := P.filter fun T => hue T ≠ c
  let G := univ.filter fun c => 1 < (R c).card
  have hf : Gᶜ.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro c hc d hd
    by_contra hcd
    have cover : P ⊆ R c ∪ R d := by
      intro T hT
      apply mem_union.mpr
      by_cases h : hue T = c
      · exact Or.inr (mem_filter.mpr ⟨hT, h ▸ hcd⟩)
      · exact Or.inl (mem_filter.mpr ⟨hT, h⟩)
    have hc' : (R c).card ≤ 1 :=
      le_of_not_gt fun h => mem_compl.mp hc (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hd' : (R d).card ≤ 1 :=
      le_of_not_gt fun h => mem_compl.mp hd (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hu := (card_le_card cover).trans (card_union_le _ _)
    change 3 ≤ P.card at hg
    omega
  rw [card_compl, Fintype.card_fin] at hf
  change 4 ≤ G.card
  omega

/-- For tags differing from M by just one letter, within one color the quotient
of that letter's index by five determines the tag. -/
theorem hue_fiber (inc : ∀ T ∈ U, M ⊆ T → ∃ a, a ∉ M ∧ T = insert a M)
    (c : Fin 5) :
    ((U.filter fun T => M ⊆ T).filter fun T => hue T = c).card ≤ (n + 4) / 5 := by
  let L := (univ : Finset (Fin n)).filter fun a => a ∉ M ∧ hue (insert a M) = c
  have sub : ((U.filter fun T => M ⊆ T).filter fun T => hue T = c) ⊆
      L.image (fun a => insert a M) := by
    intro T hT
    obtain ⟨ht, hc⟩ := mem_filter.mp hT
    obtain ⟨hu, hs⟩ := mem_filter.mp ht
    obtain ⟨a, ha, rfl⟩ := inc T hu hs
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha, hc⟩, rfl⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  suffices L.card ≤ (range ((n + 4) / 5)).card by rwa [card_range] at this
  refine card_le_card_of_injOn (fun a : Fin n => a.val / 5) ?_ ?_
  · intro a _
    apply mem_range.mpr
    change a.val / 5 < (n + 4) / 5
    omega
  · intro a ha b hb he
    obtain ⟨hna, hca⟩ := (mem_filter.mp ha).2
    obtain ⟨hnb, hcb⟩ := (mem_filter.mp hb).2
    have h := congrArg Fin.val (hca.trans hcb.symm)
    change (∑ i ∈ insert a M, i.val) % 5 = (∑ i ∈ insert b M, i.val) % 5 at h
    rw [sum_insert hna, sum_insert hnb] at h
    change a.val / 5 = b.val / 5 at he
    exact Fin.ext (by omega)

/-- No color can remove more than a fifth of the alphabet, rounded up. -/
theorem scores_all (inc : ∀ T ∈ U, M ⊆ T → ∃ a, a ∉ M ∧ T = insert a M)
    (hg : (n + 4) / 5 + 2 ≤ (U.filter fun T => M ⊆ T).card) :
    scores U M = 5 := by
  rw [scores_eq]
  have ok (c : Fin 5) : 1 < ((U.filter fun T => M ⊆ T).filter fun T => hue T ≠ c).card := by
    have hf := hue_fiber inc c
    have he := card_filter_add_card_filter_not (s := U.filter fun T => M ⊆ T)
      (fun T => hue T = c)
    simp only [ne_eq]
    omega
  rw [filter_true_of_mem (fun c _ => ok c), card_univ, Fintype.card_fin]

end PrivateTags

namespace PrivateTags
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {A B M T V : Finset α} {i j : α} {r : ℕ}

/-- The entire lower shadow of A belongs to the class marked by j. -/
def Full (F : Finset (Finset α)) (j : α) (A : Finset α) : Prop :=
  ∀ a ∈ A, insert j (A.erase a) ∈ F ∧
    ∀ N ∈ F, A.erase a ⊆ N → N = insert j (A.erase a)

/-- The base A cannot itself be a face. -/
theorem missing (hA : A.Nonempty) (hj : j ∉ A) (full : Full F j A)
    (hM : M ∈ F) : ∃ a ∈ A, a ∉ M := by
  by_contra! h
  obtain ⟨a,ha⟩ := hA
  have sub : A ⊆ M := fun _ hx => h _ hx
  have eq := (full a ha).2 M hM ((erase_subset _ _).trans sub)
  have mem := sub ha
  rw [eq] at mem
  exact hj ((mem_insert.mp mem).resolve_right (notMem_erase _ _) ▸ ha)

/-- For every maximal word M we exhibit the deletion covering its trace
inside the tag. -/
theorem cover (hA : A.Nonempty) (hj : j ∉ A) (full : Full F j A)
    (hM : M ∈ F) :
    ∃ a ∈ A, insert j (A.erase a) ∈ F ∧
      M ∩ insert j A ⊆ insert j (A.erase a) ∧ insert j (A.erase a) ⊆ insert j A := by
  obtain ⟨a,ha,miss⟩ := missing hA hj full hM
  refine ⟨a,ha,(full a ha).1,?_,insert_subset_insert j (erase_subset _ _)⟩
  intro x hx
  obtain ⟨xm,xt⟩ := mem_inter.mp hx
  rcases mem_insert.mp xt with eq|xa
  · exact mem_insert.mpr (.inl eq)
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => miss (e ▸ xm),xa⟩)

/-- The full-shadow construction gives precisely the tag property of H2. -/
theorem valid (hc : A.card = r+1) (hj : j ∉ A) (full : Full F j A) :
    ∀ M ∈ F, ∃ N ∈ F, M ∩ insert j A ⊆ N ∧ N ⊆ insert j A := by
  intro M hM
  obtain ⟨a,_,hn,hx,hs⟩ := cover (card_pos.mp (by omega)) hj full hM
  exact ⟨_,hn,hx,hs⟩

/-- In an antichain, every member inside a full tag is obtained by
deleting one letter. -/
theorem incident (anti : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    (hA : A.Nonempty) (hj : j ∉ A) (full : Full F j A)
    (hM : M ∈ F) (sub : M ⊆ insert j A) :
    ∃ a ∈ A, a ∉ M ∧ insert j A = insert a M := by
  obtain ⟨a,ha,miss⟩ := missing hA hj full hM
  have eq : M = insert j (A.erase a) := by
    refine anti.eq hM (full a ha).1 ?_
    intro x hx
    rcases mem_insert.mp (sub hx) with e|xa
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => miss (e ▸ hx),xa⟩)
  refine ⟨a,ha,miss,?_⟩
  rw [eq,insert_comm a j,insert_erase ha]

/-- Distinct incident tags meet in their common member. The tags may even
come from different choices of distinguished letter. -/
theorem meet (anti : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    (hA : A.Nonempty) (hj : j ∉ A) (fa : Full F j A)
    (hB : B.Nonempty) (hi : i ∉ B) (fb : Full F i B)
    (hne : insert j A ≠ insert i B)
    (hM : M ∈ F) (hMA : M ⊆ insert j A) (hMB : M ⊆ insert i B) :
    insert j A ∩ insert i B = M := by
  obtain ⟨a,_,_,ea⟩ := incident anti hA hj fa hM hMA
  obtain ⟨b,_,_,eb⟩ := incident anti hB hi fb hM hMB
  apply Subset.antisymm _ (subset_inter hMA hMB)
  intro x hx
  rw [ea,eb] at hx
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  by_contra miss
  have ab := ((mem_insert.mp xa).resolve_right miss).symm.trans
    ((mem_insert.mp xb).resolve_right miss)
  exact hne (by rw [ea,eb,ab])

/-- For a collection of full tags, it suffices to estimate the number of
members of F covered by at least two tags, as in the sampling argument. -/
theorem incidence_bound (anti : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    (U : Finset (Finset α)) (w : ℕ)
    (tags : ∀ T ∈ U, ∃ j A, A.Nonempty ∧ j ∉ A ∧ Full F j A ∧ T = insert j A)
    (bound : F.card + U.card ≤ w +
      (F.filter fun M => 1 < (U.filter fun T => M ⊆ T).card).card) :
    (∀ T ∈ U, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
    F.card + U.card ≤ w + (F.filter fun M => ∃ T ∈ U, ∃ V ∈ U, T ∩ V = M).card := by
  constructor
  · intro T ht M hm
    obtain ⟨j,A,ha,hj,fa,rfl⟩ := tags T ht
    obtain ⟨_,_,hn,hx,hs⟩ := cover ha hj fa hm
    exact ⟨_,hn,hx,hs⟩
  apply bound.trans
  apply Nat.add_le_add_left
  apply card_le_card
  intro M hm
  obtain ⟨hM,double⟩ := mem_filter.mp hm
  obtain ⟨T,ht,V,hv,hne⟩ := one_lt_card.mp double
  obtain ⟨tU,mt⟩ := mem_filter.mp ht
  obtain ⟨vU,mv⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hM,T,tU,V,vU,?_⟩
  obtain ⟨j,A,ha,hj,fa,rfl⟩ := tags T tU
  obtain ⟨i,B,hb,hi,fb,rfl⟩ := tags V vU
  exact meet anti ha hj fa hb hi fb hne hM mt mv

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ}

private lemma swap_count {α β : Type*} (A : Finset α) (B : Finset β)
    (p : α → β → Prop) [∀ i j, Decidable (p i j)] :
    (∑ i ∈ A, (B.filter fun j => p i j).card) =
      ∑ j ∈ B, (A.filter fun i => p i j).card := by
  simp only [card_filter]
  exact sum_comm

/-- Drop a single color class. If the total gain across all five choices
exceeds 5e, one of the resulting families saves at least e+1 positions. -/
theorem pick {F H U : Finset (Finset (Fin n))} {w e : ℕ}
    (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (sub : H ⊆ F) (size : F.card = w + e + 1)
    (tags : ∀ T ∈ U, ∃ j A, A.Nonempty ∧ j ∉ A ∧ Full F j A ∧ T = insert j A)
    (gain : 4 * U.card + 5 * e < ∑ M ∈ H, scores U M) :
    ∃ V : Finset (Finset (Fin n)),
      (∀ T ∈ V, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
      F.card + V.card ≤ w + (F.filter fun M => ∃ A ∈ V, ∃ D ∈ V, A ∩ D = M).card := by
  let V (c : Fin 5) := U.filter fun T => hue T ≠ c
  let L (c : Fin 5) := (F.filter fun M => 1 < ((V c).filter fun T => M ⊆ T).card).card
  have hits : (∑ M ∈ F, scores U M) = ∑ c, L c :=
    swap_count F univ (fun M c => 1 < ((V c).filter fun T => M ⊆ T).card)
  have cost : (∑ c, (V c).card) = U.card * 4 := by
    unfold V
    rw [swap_count univ U (fun c T => hue T ≠ c)]
    refine sum_const_nat fun T _ => ?_
    have t := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
      (fun c => hue T = c)
    have hh : (univ.filter fun c => hue T = c) = {hue T} := by ext; simp only [eq_comm, mem_filter, mem_univ, true_and, mem_singleton]
    rw [hh, card_singleton, card_univ, Fintype.card_fin] at t
    exact Nat.add_left_cancel (show 1 + _ = 1 + 4 from t)
  by_contra no
  have low (c : Fin 5) (_ : c ∈ univ) : L c ≤ (V c).card + e := by
    by_contra! h
    apply no
    apply Exists.intro (V c)
    refine incidence_bound anti _ _ (fun T ht => tags T (mem_filter.mp ht).1) ?_
    change F.card + (V c).card ≤ w + L c
    omega
  have all := sum_le_sum low
  rw [sum_add_distrib, cost, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  have b := gain.trans_le (sum_le_sum_of_subset sub)
  rw [hits] at b
  omega

end PrivateTags

namespace PrivateTags
open Finset
variable {n r s : ℕ} {F B H : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}
  {j : Fin n} {T M : Finset (Fin n)}

/-- The class supplies one tag for each complete upper shadow. -/
def pool (j : Fin n) (r : ℕ) (H : Finset (Finset (Fin n))) :=
  univ.filter fun T : Finset (Fin n) => j ∈ T ∧ T.card = r+2 ∧ ∀ x ∈ T.erase j, T.erase x ∈ H

lemma marked_sub (h : labelsOk F B lab) : marked B lab j r ⊆ layers j r := by
  intro M hm
  obtain ⟨mb,eq,hc⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_univ _,eq ▸ (h.2 M mb).1,hc⟩

lemma pool_complete (h : labelsOk F B lab)
    (ht : T ∈ pool j r (marked B lab j r)) :
    ∃ i A, A.Nonempty ∧ i ∉ A ∧ Full F i A ∧ T = insert i A := by
  obtain ⟨hj,hc,rest⟩ := (mem_filter.mp ht).2
  refine ⟨j,T.erase j,card_pos.mp (by rw [card_erase_of_mem hj,hc]; omega),
    notMem_erase _ _,?_,(insert_erase hj).symm⟩
  intro x hx
  obtain ⟨m,eq,_⟩ := mem_filter.mp (rest x hx)
  obtain ⟨inT,uniq⟩ := h.2 _ m
  rw [eq] at inT uniq
  rw [erase_right_comm, insert_erase inT]
  exact ⟨h.1 m,uniq⟩

private lemma pool_size (j : Fin n) (r : ℕ) (H : Finset (Finset (Fin n))) :
    (r+1) * (pool j r H).card ≤
      ∑ M ∈ H, ((pool j r H).filter fun T => M ⊆ T).card := by
  rw [swap_count H _ (fun M T => M ⊆ T), mul_comm]
  have unit : ∑ _T ∈ pool j r H, (r+1) = (pool j r H).card * (r+1) := sum_const_nat (fun _ _ => rfl)
  rw [← unit]
  refine sum_le_sum fun T ht => ?_
  obtain ⟨hj,hc,rest⟩ := (mem_filter.mp ht).2
  have eq : r+1 = (T.erase j).card := by rw [card_erase_of_mem hj,hc]; omega
  rw [eq]
  refine card_le_card_of_injOn (fun a => T.erase a)
    (fun a ha => mem_filter.mpr ⟨rest a ha,erase_subset _ _⟩) ?_
  intro a ha b hb he
  by_contra diff
  have h : b ∈ T.erase a := mem_erase.mpr ⟨Ne.symm diff,(mem_erase.mp hb).2⟩
  change T.erase a = T.erase b at he
  rw [he] at h
  exact notMem_erase b T h

private lemma cover_cost (A : Finset (Finset (Fin n))) (M : Finset (Fin n))
    (h : ∀ T ∈ A, (T \ M).card = 1) :
    (A.biUnion (fun T => T \ M)).card ≤ A.card := by
  exact card_biUnion_le.trans (le_of_eq ((sum_const_nat h).trans (mul_one _)))

set_option maxHeartbeats 600000 in
private lemma one_step (sub : H ⊆ layers j r) (hs : n = r+s+1) (hm : M ∈ H) :
    s ≤ ((pool j r H).filter fun T => M ⊆ T).card +
      (((layers j r \ H).filter fun N => (M \ N).card = 1)).card := by
  obtain ⟨hj,hc⟩ := (mem_filter.mp (sub hm)).2
  let A := (pool j r H).filter fun T => M ⊆ T
  let C := (layers j r \ H).filter fun N => (M \ N).card = 1
  have good : ∀ T ∈ A, (T \ M).card = 1 := by
    intro T ht
    obtain ⟨hp,st⟩ := mem_filter.mp ht
    rw [card_sdiff_of_subset st,(mem_filter.mp hp).2.2.1,hc]
    omega
  have bad : ∀ T ∈ C, (T \ M).card = 1 := by
    intro T ht
    obtain ⟨hp,st⟩ := mem_filter.mp ht
    have e := (mem_filter.mp (mem_sdiff.mp hp).1).2.2
    exact (card_sdiff_comm (e.trans hc.symm)).trans st
  have cov : Mᶜ ⊆ A.biUnion (fun T => T \ M) ∪ C.biUnion (fun T => T \ M) := by
    intro b hb
    have bm := mem_compl.mp hb
    have bt := mem_insert_self b M
    have jt : j ∈ insert b M := mem_insert_of_mem hj
    have ct : (insert b M).card = r+2 := by rw [card_insert_of_notMem bm,hc]
    by_cases ok : ∀ x ∈ (insert b M).erase j, (insert b M).erase x ∈ H
    · exact mem_union_left _ (mem_biUnion.mpr ⟨insert b M,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,jt,ct,ok⟩,subset_insert _ _⟩,
        mem_sdiff.mpr ⟨bt,bm⟩⟩)
    by_cases hx : ∃ x ∈ (insert b M).erase j, (insert b M).erase x ∉ H
    case neg => exact (ok (fun x hx1 => by by_contra h; exact hx ⟨x,hx1,h⟩)).elim
    obtain ⟨x,hx,out⟩ := hx
    obtain ⟨xj,xt⟩ := mem_erase.mp hx
    have xb : x ≠ b := by rintro rfl; rw [erase_insert bm] at out; exact out hm
    have xm := (mem_insert.mp xt).resolve_left xb
    let N := (insert b M).erase x
    have hN : N ∈ layers j r := mem_filter.mpr ⟨mem_univ _,
      mem_erase.mpr ⟨Ne.symm xj,jt⟩,by dsimp only [N]; rw [card_erase_of_mem xt,ct]; omega⟩
    have eq : M \ N = {x} := by
      ext z
      simp only [N,mem_sdiff,mem_erase,mem_insert,mem_singleton]
      by_cases ze : z = x
      · simp only [ze, xm, ne_eq, not_true_eq_false, or_true, and_true, not_false_eq_true, and_self]
      · simp only [ne_eq, ze, not_false_eq_true, true_and, not_or, iff_false, not_and, Decidable.not_not]; exact fun h _ => h
    exact mem_union_right _ (mem_biUnion.mpr ⟨N,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hN,out⟩,by rw [eq,card_singleton]⟩,
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm xb,bt⟩,bm⟩⟩)
  have size := (card_le_card cov).trans (card_union_le _ _)
  rw [card_compl,Fintype.card_fin,hc,show n - (r+1) = s by omega] at size
  exact size.trans (Nat.add_le_add (cover_cost _ _ good) (cover_cost _ _ bad))

end PrivateTags

namespace PrivateTags
open Finset
variable {n r s : ℕ} {F B H : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}
  {j : Fin n} {T M : Finset (Fin n)}

private lemma all_steps (sub : H ⊆ layers j r) (hs : n = r+s+1) :
    H.card * s ≤
      (∑ M ∈ H, ((pool j r H).filter fun T => M ⊆ T).card) +
        (outgoing j r H).card := by
  have b := sum_le_sum (s := H) (fun _ hm => one_step sub hs hm)
  rw [sum_const_nat (m := s) (fun _ _ => rfl), sum_add_distrib] at b
  rw [outgoing, card_filter, sum_product]
  simpa only [card_filter] using b

set_option maxHeartbeats 600000 in
private lemma one_score (hs : n = r+s+1) (close : r ≤ s+1)
    (lo : 4 ≤ s) (hm : M ∈ layers j r) :
    5 * ((pool j r H).filter fun T => M ⊆ T).card ≤
    (s - 1) * scores (pool j r H) M + 5 := by
  let U := pool j r H
  let A := U.filter fun T => M ⊆ T
  have inc : ∀ T ∈ U, M ⊆ T → ∃ a, a ∉ M ∧ T = insert a M := by
    intro T ht sub
    have hc := (mem_filter.mp hm).2.2
    have ht' := (mem_filter.mp ht).2.2.1
    have d : (T \ M).card = 1 := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (T \ M).card)
    obtain ⟨ta,na⟩ := mem_sdiff.mp ha
    exact ⟨a,na,(eq_of_subset_of_card_le (insert_subset ta sub)
      (by rw [card_insert_of_notMem na]; omega)).symm⟩
  have size : A.card ≤ s := by
    have cover : A.card ≤ Mᶜ.card := by
      have ex : ∀ T ∈ A, ∃ a, a ∉ M ∧ T = insert a M :=
        fun T ht => inc T (mem_filter.mp ht).1 (mem_filter.mp ht).2
      have ex' : ∀ T : A, ∃ a, a ∉ M ∧ T.val = insert a M :=
        fun T => ex T T.property
      let f (T : A) := Classical.choose (ex' T)
      have good (T : A) : f T ∉ M ∧ T.val = insert (f T) M := Classical.choose_spec (ex' T)
      let g : A → ↥(Mᶜ) := fun T => ⟨f T,mem_compl.mpr (good T).1⟩
      have inj : Function.Injective g := by
        intro x y he
        have hxy : f x = f y := congrArg Subtype.val he
        exact Subtype.ext ((good x).2.trans (by rw [hxy,← (good y).2]))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
    rw [card_compl,Fintype.card_fin,(mem_filter.mp hm).2.2] at cover
    omega
  change 5 * A.card ≤ (s-1) * scores U M + 5
  by_cases many : (n+4)/5+2 ≤ A.card
  · rw [scores_all inc many]
    omega
  by_cases three : 3 ≤ A.card
  · have hq := Nat.mul_le_mul_left (s-1) (scores_three (U := U) (M := M) three)
    have upper : n + 4 ≤ 2*s+6 := by omega
    have val : 5*A.card ≤ 4*(s-1)+5 := by
      by_cases sh : s ≤ 4 <;> omega
    omega
  by_cases two : 2 ≤ A.card
  · have hq := Nat.mul_le_mul_left (s-1) (scores_two (U := U) (M := M) two)
    omega
  omega

end PrivateTags

namespace PrivateTags
open Finset
variable {n r s : ℕ} {F B H : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}
  {j : Fin n}

set_option maxHeartbeats 600000 in
private lemma gain_arith (R s e a u g q d : ℕ) (hs : 4 ≤ s) (hr : s ≤ R)
    (uBound : R*u ≤ g) (gBound : a*s ≤ g+d)
    (qBound : 5*g ≤ (s-1)*q + a*5)
    (saving : 5*R*(s-1)*e + (5*R-4*s+4)*d < (5*R-4*s)*(s-1)*a) :
    4*u + 5*e < q := by
  by_contra! h
  have pq := qBound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  have cq := Nat.mul_le_mul_left R pq
  have cu := Nat.mul_le_mul_left (4*(s-1)) uBound
  have cg := Nat.mul_le_mul_left (5*R-4*s+4) gBound
  have c1 : 5*R-4*s+4*(s-1)+4 = 5*R := by omega
  have c2 : (5*R-4*s+4)*s = (5*R-4*s)*(s-1) + 5*R := by
    have e1 : 5*R-4*s + 4*s = 5*R := by omega
    have e2 : s-1+1 = s := by omega
    linarith only [e1,congrArg (fun x => (5*R-4*s)*x) e2]
  linarith only [saving,cq,cu,cg,congrArg (fun x => x*g) c1,congrArg (fun x => x*a) c2]

/-- A large class with small swap boundary admits a selection saving e+1. -/
theorem compress_class (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r s w e : ℕ)
    (dim : n = r+s+1) (close : r ≤ s+1) (close' : s ≤ r+1) (lo : 4 ≤ s)
    (size : F.card = w + e + 1)
    (saving : 5*(r+1)*(s-1)*e +
        (5*(r+1)-4*s+4)*(outgoing j r (marked B lab j r)).card <
        (5*(r+1)-4*s)*(s-1)*(marked B lab j r).card) :
    ∃ V : Finset (Finset (Fin n)),
      (∀ T ∈ V, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
      F.card + V.card ≤ w + (F.filter fun M => ∃ A ∈ V, ∃ D ∈ V, A ∩ D = M).card := by
  let H := marked B lab j r
  let U := pool j r H
  have sub : H ⊆ layers j r := marked_sub ok
  have inF : H ⊆ F := (filter_subset _ _).trans ok.1
  refine pick (U := U) anti inF size (fun _ ht => pool_complete ok ht) ?_
  refine gain_arith (r+1) s e H.card U.card _ _ _ lo close'
    (pool_size j r H) (all_steps sub dim) ?_ saving
  have t := sum_le_sum (s := H) (fun M hm => one_score (H := H) dim close lo (sub hm))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const_nat (m := 5) (fun _ _ => rfl)] at t
  exact t

end PrivateTags

/-!
The directed edge boundary in the Johnson graph. Average the directed cut
metric over relabelings. Each edge has the same average cost, and a shortest
path between two vertices uses one swap per element of their difference.
-/

namespace PrivateTags
open Finset
variable {α : Type*} [DecidableEq α]

/-- An ordered pair crosses out of H by a single swap. -/
def swapsOut (X H : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  (H ×ˢ (X \ H)).filter fun e => (e.1 \ e.2).card = 1

namespace Johnson

private def flip (A : Finset α) (x y : α) := insert y (A.erase x)

private lemma flip_facts {A : Finset α} {x y : α} (hx : x ∈ A) (hy : y ∉ A) :
    (flip A x y).card = A.card ∧ A \ flip A x y = {x} ∧ flip A x y \ A = {y} := by
  have ne : x ≠ y := by rintro rfl; exact hy hx
  refine ⟨?_,?_,?_⟩
  · have h : y ∉ A.erase x := fun hy' => hy (mem_erase.mp hy').2
    have := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
    rw [flip,card_insert_of_notMem h,card_erase_of_mem hx]
    omega
  · ext z
    by_cases h : z = x
    · simp only [flip, h, mem_sdiff, hx, mem_insert, ne, mem_erase, ne_eq, not_true_eq_false,
        and_true, or_self, not_false_eq_true, and_self, mem_singleton]
    simp only [flip, mem_sdiff, mem_insert, mem_erase, ne_eq, h, not_false_eq_true,
        true_and, not_or, mem_singleton, iff_false, not_and, Decidable.not_not]
    exact fun h _ => h
  · ext z
    by_cases h : z = y
    · simp only [flip, h, mem_sdiff, mem_insert, mem_erase, ne_eq, hy, and_false,
        or_false, not_false_eq_true, and_self, mem_singleton]
    simp only [flip, mem_sdiff, mem_insert, h, mem_erase, ne_eq, false_or,
        mem_singleton, iff_false, not_and, Decidable.not_not, and_imp, imp_self, implies_true]

omit [DecidableEq α] in
private lemma map_trans (A : Finset α) (σ τ : Equiv.Perm α) :
    A.map (σ.trans τ).toEmbedding = (A.map σ.toEmbedding).map τ.toEmbedding := by
  rw [map_map]
  rfl

private lemma swap_outside {A : Finset α} {x y : α} (hx : x ∉ A) (hy : y ∉ A) :
    A.map (Equiv.swap x y).toEmbedding = A := by
  apply eq_of_subset_of_card_le _ (by simp only [card_map, Std.le_refl])
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
  have tx : t ≠ x := fun e => hx (e ▸ ht)
  have ty : t ≠ y := fun e => hy (e ▸ ht)
  simpa only [Function.Embedding.coeFn_mk, Equiv.swap_apply_of_ne_of_ne tx ty] using ht

omit [DecidableEq α] in
private lemma mapped_outside {A B : Finset α} {x : α} (σ : Equiv.Perm α)
    (h : A.map σ.toEmbedding = B) (hx : x ∉ A) : σ x ∉ B := by
  rw [← h]
  intro hin
  obtain ⟨y,hy,eq⟩ := mem_map.mp hin
  exact hx (σ.injective eq ▸ hy)

private lemma align {A B : Finset α} (hc : A.card = B.card)
    {x y z t : α} (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ B) (ht : t ∉ B)
    (xy : x ≠ y) (zt : z ≠ t) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = B ∧ σ x = z ∧ σ y = t := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq A B hc
  let τ := π.trans (Equiv.swap (π x) z)
  have hτ : A.map τ.toEmbedding = B := by
    rw [map_trans,hπ,swap_outside (mapped_outside π hπ hx) hz]
  have tx : τ x = z := Equiv.swap_apply_left _ _
  have nz : z ≠ τ y := tx ▸ τ.injective.ne xy
  refine ⟨τ.trans (Equiv.swap (τ y) t),?_,?_,Equiv.swap_apply_left _ _⟩
  · rw [map_trans,hτ,swap_outside (mapped_outside τ hτ hy) ht]
  · rw [Equiv.trans_apply,tx,Equiv.swap_apply_of_ne_of_ne nz zt]

private lemma structure_edge {A B : Finset α} (hc : A.card = B.card)
    (adj : (A \ B).card = 1) :
    ∃ x y, x ∉ A ∩ B ∧ y ∉ A ∩ B ∧ x ≠ y ∧
      insert x (A ∩ B) = A ∧ insert y (A ∩ B) = B := by
  obtain ⟨x,hx⟩ := card_eq_one.mp adj
  obtain ⟨y,hy⟩ := card_eq_one.mp ((card_sdiff_comm hc).symm.trans adj)
  have ⟨xa,xb⟩ := mem_sdiff.mp (show x ∈ A \ B by rw [hx]; simp only [mem_singleton])
  have ⟨yb,ya⟩ := mem_sdiff.mp (show y ∈ B \ A by rw [hy]; simp only [mem_singleton])
  refine ⟨x,y,fun h => xb (mem_inter.mp h).2,fun h => ya (mem_inter.mp h).1,
    fun e => ya (e ▸ xa),?_,?_⟩
  · apply Subset.antisymm (insert_subset xa inter_subset_left) _
    intro a ha
    by_cases ab : a ∈ B
    · exact mem_insert_of_mem (mem_inter.mpr ⟨ha,ab⟩)
    have h : a ∈ A \ B := mem_sdiff.mpr ⟨ha,ab⟩
    rw [hx] at h
    exact mem_insert.mpr (.inl (mem_singleton.mp h))
  · apply Subset.antisymm (insert_subset yb inter_subset_right) _
    intro a ha
    by_cases ab : a ∈ A
    · exact mem_insert_of_mem (mem_inter.mpr ⟨ab,ha⟩)
    have h : a ∈ B \ A := mem_sdiff.mpr ⟨ha,ab⟩
    rw [hy] at h
    exact mem_insert.mpr (.inl (mem_singleton.mp h))

set_option maxHeartbeats 600000 in
private lemma edge_transitive {A B C D : Finset α} {r : ℕ}
    (ha : A.card = r) (hb : B.card = r) (hc : C.card = r) (hd : D.card = r)
    (hab : (A \ B).card = 1) (hcd : (C \ D).card = 1) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = C ∧ B.map σ.toEmbedding = D := by
  obtain ⟨x,y,hx,hy,xy,ax,by'⟩ := structure_edge (ha.trans hb.symm) hab
  obtain ⟨z,t,hz,ht,zt,cz,dt⟩ := structure_edge (hc.trans hd.symm) hcd
  have same : (A ∩ B).card = (C ∩ D).card := by
    have := card_sdiff_add_card_inter A B
    have := card_sdiff_add_card_inter C D
    omega
  obtain ⟨σ,hσ,sx,sy⟩ := align same hx hy hz ht xy zt
  refine ⟨σ,?_,?_⟩
  · rw [← ax, map_insert, hσ]
    exact (congrArg (fun u => insert u (C ∩ D)) sx).trans cz
  · rw [← by', map_insert, hσ]
    exact (congrArg (fun u => insert u (C ∩ D)) sy).trans dt

variable [Fintype α]

private def cost (H : Finset (Finset α)) (A B : Finset α) : ℕ :=
  if A ∈ H ∧ B ∉ H then 1 else 0

private def avg (H : Finset (Finset α)) (A B : Finset α) : ℕ :=
  ∑ σ : Equiv.Perm α, cost H (A.map σ.toEmbedding) (B.map σ.toEmbedding)

private lemma triangle (H : Finset (Finset α)) (A B C : Finset α) :
    avg H A C ≤ avg H A B + avg H B C := by
  unfold avg
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro σ _
  unfold cost
  by_cases h : B.map σ.toEmbedding ∈ H
  · simp only [h, not_true_eq_false, and_false, ↓reduceIte, true_and, ite_not, zero_add]
    split <;> simp_all
  · simp only [h, not_false_eq_true, and_true, false_and, ↓reduceIte, add_zero]
    split <;> simp_all

private lemma symmetric (H : Finset (Finset α)) (A B : Finset α) (σ : Equiv.Perm α) :
    avg H (A.map σ.toEmbedding) (B.map σ.toEmbedding) = avg H A B := by
  let e : Equiv.Perm α ≃ Equiv.Perm α :=
    ⟨fun τ => σ.trans τ, fun τ => σ.symm.trans τ,
     fun τ => by ext; simp only [Equiv.trans_apply, Equiv.apply_symm_apply], fun τ => by ext; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]⟩
  apply Fintype.sum_equiv e
  intro τ
  change _ = cost H (A.map (σ.trans τ).toEmbedding) (B.map (σ.trans τ).toEmbedding)
  rw [map_trans,map_trans]

private lemma shortest (H : Finset (Finset α)) {r L : ℕ}
    (unit : ∀ A B : Finset α, A.card = r → B.card = r → (A \ B).card = 1 →
      avg H A B = L) (A B : Finset α) (ha : A.card = r) (hb : B.card = r) :
    avg H A B ≤ (A \ B).card * L := by
  generalize he : (A \ B).card = n
  induction n generalizing A with
  | zero =>
    have sub : A ⊆ B := by
      by_contra h
      exact (card_pos.mpr (sdiff_nonempty.mpr h)).ne' he
    have e := eq_of_subset_of_card_le sub (ha.trans hb.symm).symm.le
    simp only [avg, cost, e, and_not_self, ↓reduceIte, sum_const_zero, zero_mul, Std.le_refl]
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (A \ B).card)
    have rev := card_sdiff_comm (ha.trans hb.symm)
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (B \ A).card)
    have ⟨xa,xb⟩ := mem_sdiff.mp hx
    have ⟨yb,ya⟩ := mem_sdiff.mp hy
    obtain ⟨hc,ac,_⟩ := flip_facts xa ya
    have adj := unit A (flip A x y) ha (hc.trans ha) (by rw [ac,card_singleton])
    have rest : flip A x y \ B = (A \ B).erase x := by
      ext z
      by_cases e : z = y
      · simp only [e, mem_sdiff, yb, not_true_eq_false, and_false, mem_erase, ne_eq]
      simp only [flip, mem_sdiff, mem_insert, e, mem_erase, ne_eq, false_or, and_assoc]
    have bound := ih (flip A x y) (hc.trans ha)
      (by rw [rest,card_erase_of_mem hx,he,Nat.add_sub_cancel])
    apply (triangle H A (flip A x y) B).trans
    rw [adj,Nat.succ_mul,Nat.add_comm (n*L)]
    exact Nat.add_le_add_left bound _

private def renamePair (σ : Equiv.Perm α) (p : Finset α × Finset α) :=
  (p.1.map σ.toEmbedding,p.2.map σ.toEmbedding)

omit [Fintype α] [DecidableEq α] in
private lemma unrename (σ : Equiv.Perm α) (p : Finset α × Finset α) :
    renamePair σ.symm (renamePair σ p) = p := by
  rcases p with ⟨A,B⟩
  simp only [renamePair, ← map_trans, Equiv.self_trans_symm, Equiv.refl_toEmbedding, map_refl]

private lemma average_sum (H : Finset (Finset α)) (T : Finset (Finset α × Finset α))
    (stable : ∀ σ : Equiv.Perm α, ∀ e ∈ T, renamePair σ e ∈ T) :
    (∑ e ∈ T, avg H e.1 e.2) = Fintype.card (Equiv.Perm α) *
      (T.filter fun e => e.1 ∈ H ∧ e.2 ∉ H).card := by
  unfold avg
  rw [sum_comm,← card_univ]
  apply sum_const_nat
  intro σ _
  rw [card_filter]
  refine sum_bij' (fun p _ => renamePair σ p) (fun p _ => renamePair σ.symm p)
    (stable σ) (stable σ.symm) (fun p _ => unrename σ p) ?_ (fun _ _ => rfl)
  intro p _
  exact unrename σ.symm p

set_option maxHeartbeats 600000 in
private lemma all_distance {m r : ℕ} (hm : Fintype.card α = m) (hm0 : 0 < m)
    (X : Finset (Finset α)) (hX : ∀ A, A ∈ X ↔ A.card = r)
    (hw : X.card = m.choose r) :
    m * (∑ e ∈ X ×ˢ X, (e.1 \ e.2).card) =
      X.card * (r * (X.card * (m-r))) := by
  have avoid (x : α) : m * (X.filter fun B => x ∉ B).card = X.card * (m - r) := by
    have e : (X.filter fun B => x ∉ B) = powersetCard r (univ.erase x) := by
      ext B
      rw [mem_filter,hX,mem_powersetCard]
      constructor
      · rintro ⟨hb,hx⟩
        exact ⟨fun y hy => mem_erase.mpr ⟨fun eq => hx (eq ▸ hy),mem_univ _⟩,hb⟩
      · rintro ⟨sub,hb⟩
        exact ⟨hb,fun hx => notMem_erase x univ (sub hx)⟩
    rw [e,card_powersetCard,card_erase_of_mem (mem_univ x),card_univ,hm,hw,mul_comm]
    have h := Nat.choose_mul_succ_eq (m-1) r
    rwa [Nat.sub_add_cancel hm0] at h
  rw [sum_product,mul_sum]
  apply sum_const_nat
  intro A hA
  dsimp only
  simp_rw [sdiff_eq_filter,card_filter]
  rw [sum_comm,mul_sum]
  have h := sum_const_nat (s := A) (m := X.card * (m-r))
    (f := fun x => m * (X.filter fun B => x ∉ B).card) (fun x _ => avoid x)
  simpa only [card_filter,(hX A).mp hA] using h

private def edges (X : Finset (Finset α)) :=
  (X ×ˢ X).filter fun e => (e.1 \ e.2).card = 1

private lemma enough_edges {m r : ℕ} (hm : Fintype.card α = m)
    (X : Finset (Finset α)) (hX : ∀ A, A ∈ X ↔ A.card = r) :
    X.card * (r * (m-r)) ≤ (edges X).card := by
  rw [edges,card_filter,sum_product,← sum_const_nat (s := X) (f := fun _ => r * (m-r))
    (m := r * (m-r)) (fun _ _ => rfl)]
  apply sum_le_sum
  intro A hA
  dsimp only
  rw [← card_filter]
  have ha := (hX A).mp hA
  have size : (A ×ˢ Aᶜ).card = r * (m-r) := by rw [card_product,card_compl,hm,ha]
  rw [← size]
  apply card_le_card_of_injOn (fun p : α × α => flip A p.1 p.2)
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hc,he,_⟩ := flip_facts hx (mem_compl.mp hy)
    exact mem_filter.mpr ⟨(hX _).mpr (hc.trans ha),by rw [he,card_singleton]⟩
  intro p hp q hq eq
  obtain ⟨px,py⟩ := mem_product.mp hp
  obtain ⟨qx,qy⟩ := mem_product.mp hq
  obtain ⟨_,pa,pb⟩ := flip_facts px (mem_compl.mp py)
  obtain ⟨_,qa,qb⟩ := flip_facts qx (mem_compl.mp qy)
  change flip A p.1 p.2 = flip A q.1 q.2 at eq
  rw [eq,qa] at pa
  rw [eq,qb] at pb
  exact Prod.ext (singleton_inj.mp pa.symm) (singleton_inj.mp pb.symm)

omit [Fintype α] in
private lemma crossing_all (X H : Finset (Finset α)) (hh : H ⊆ X) :
    ((X ×ˢ X).filter fun e => e.1 ∈ H ∧ e.2 ∉ H) = H ×ˢ (X \ H) := by
  ext e
  simp only [mem_filter,mem_product,mem_sdiff]
  exact ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨hh h.1,h.2.1⟩,h.1,h.2.2⟩⟩

omit [Fintype α] in
private lemma crossing_edges (X H : Finset (Finset α)) (hh : H ⊆ X) :
    ((edges X).filter fun e => e.1 ∈ H ∧ e.2 ∉ H) = swapsOut X H := by
  rw [swapsOut,← crossing_all X H hh]
  ext e
  simp only [edges,mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

end Johnson
open Johnson

/-- The Johnson graph on r-subsets of an m-element type has directed
boundary at least m times the normalized product of the two part sizes. -/
theorem johnson_bound [Fintype α] {m r : ℕ} (hm : Fintype.card α = m)
    (hr : 0 < r) (hrm : r < m) (H : Finset (Finset α))
    (hh : H ⊆ powersetCard r (univ : Finset α)) :
    m * H.card * (m.choose r - H.card) ≤
      m.choose r * (swapsOut (powersetCard r univ) H).card := by
  let X := powersetCard r (univ : Finset α)
  let P := Fintype.card (Equiv.Perm α)
  have hw : X.card = m.choose r := by rw [show X = powersetCard r univ from rfl,
    card_powersetCard,card_univ,hm]
  have hX (A : Finset α) : A ∈ X ↔ A.card = r := mem_powersetCard_univ
  have large := enough_edges hm X hX
  have positive : 0 < X.card * (r * (m-r)) := by
    rw [hw]
    exact Nat.mul_pos (Nat.choose_pos hrm.le) (Nat.mul_pos hr (Nat.sub_pos_of_lt hrm))
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le positive large)
  obtain ⟨hab,adj⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  let L := avg H p.1 p.2
  have unit (A B : Finset α) (hA : A.card = r) (hB : B.card = r)
      (edge : (A \ B).card = 1) : avg H A B = L := by
    obtain ⟨σ,eA,eB⟩ := edge_transitive hA hB ((hX _).mp ha) ((hX _).mp hb) edge adj
    rw [← symmetric H A B σ,eA,eB]
  have stable (σ : Equiv.Perm α) (e) (he : e ∈ X ×ˢ X) : renamePair σ e ∈ X ×ˢ X := by
    simpa only [renamePair,mem_product,hX,card_map] using he
  have allpairs : (∑ e ∈ X ×ˢ X, avg H e.1 e.2) = P * (H.card * (X.card - H.card)) := by
    rw [average_sum H _ stable,crossing_all X H hh,card_product,card_sdiff_of_subset hh]
  have bound : (∑ e ∈ X ×ˢ X, avg H e.1 e.2) ≤ (∑ e ∈ X ×ˢ X, (e.1 \ e.2).card) * L := by
    rw [sum_mul]
    apply sum_le_sum
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_product.mp he
    exact shortest H unit _ _ ((hX _).mp h₁) ((hX _).mp h₂)
  have stable_edges (σ : Equiv.Perm α) (e) (he : e ∈ edges X) : renamePair σ e ∈ edges X := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨stable σ e h₁,?_⟩
    simp only [renamePair,← Finset.map_sdiff,card_map,h₂]
  have incident : (edges X).card * L = P * (swapsOut X H).card := by
    have unit' : ∀ e ∈ edges X, avg H e.1 e.2 = L := by
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_filter.mp he
      obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
      exact unit _ _ ((hX _).mp h₃) ((hX _).mp h₄) h₂
    rw [← sum_const_nat unit',average_sum H _ stable_edges,crossing_edges X H hh]
  rw [← hw]
  apply Nat.le_of_mul_le_mul_left (c := P) _ (show 0 < P from Fintype.card_pos)
  calc
    P * (m * H.card * (X.card - H.card))
        = m * (P * (H.card * (X.card - H.card))) := by ring
    _ = m * ∑ e ∈ X ×ˢ X, avg H e.1 e.2 := by rw [allpairs]
    _ ≤ m * ((∑ e ∈ X ×ˢ X, (e.1 \ e.2).card) * L) := Nat.mul_le_mul_left m bound
    _ = X.card * (X.card * (r * (m-r)) * L) := by
      rw [← mul_assoc,all_distance hm (by omega) X hX hw]
      ring
    _ ≤ X.card * ((edges X).card * L) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L large)
    _ = P * (X.card * (swapsOut X H).card) := by rw [incident]; ring

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ}

/-- Remove the common marked letter and apply the Johnson graph expansion
on the remaining alphabet. Adding the letter back preserves every swap. -/
theorem layer_bound (j : Fin n) (r : ℕ) (hr : 0 < r) (hrn : r < n - 1)
    (H : Finset (Finset (Fin n))) (sub : H ⊆ layers j r) :
    (n-1) * H.card * ((n-1).choose r - H.card) ≤
      (n-1).choose r * (outgoing j r H).card ∧ H.card ≤ (n-1).choose r := by
  let Y := (univ : Finset (Fin n)).erase j
  let e : (↥Y) ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  let withLetter (A : Finset (↥Y)) := insert j (A.map e)
  let X := powersetCard r (univ : Finset (↥Y))
  have cardY : Fintype.card (↥Y) = n - 1 := by
    rw [Fintype.card_coe,show Y = univ.erase j from rfl,card_erase_of_mem (mem_univ j),
      card_univ,Fintype.card_fin]
  have noJ (A : Finset (↥Y)) : j ∉ A.map e := by
    intro h
    obtain ⟨a,_,eq⟩ := mem_map.mp h
    exact (mem_erase.mp a.2).1 eq
  have inj : Function.Injective withLetter := by
    intro A B eq
    have h := congrArg (fun S : Finset (Fin n) => S.erase j) eq
    simp only [withLetter,erase_insert (noJ _)] at h
    exact map_injective e h
  have size (A : Finset (↥Y)) : (withLetter A).card = A.card + 1 := by
    rw [show withLetter A = insert j (A.map e) from rfl,card_insert_of_notMem (noJ A),card_map]
  have land {A} (h : A ∈ X) : withLetter A ∈ layers j r := by
    refine mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _,?_⟩
    rw [size,mem_powersetCard_univ.mp h]
  have cover {M} (hM : M ∈ layers j r) : ∃ A ∈ X, withLetter A = M := by
    obtain ⟨_,hj,hcard⟩ := mem_filter.mp hM
    let A := univ.filter fun x : ↥Y => e x ∈ M
    have eq : withLetter A = M := by
      ext x
      constructor
      · intro hx
        rcases mem_insert.mp hx with eq | ha
        · exact eq.symm ▸ hj
        obtain ⟨y,hy,rfl⟩ := mem_map.mp ha
        exact (mem_filter.mp hy).2
      · intro hx
        by_cases eq : x = j
        · exact mem_insert.mpr (.inl eq)
        let y : ↥Y := ⟨x,mem_erase.mpr ⟨eq,mem_univ _⟩⟩
        exact mem_insert_of_mem (mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ y,hx⟩,rfl⟩)
    have h := size A
    rw [eq,hcard] at h
    exact ⟨A,mem_powersetCard_univ.mpr (by omega),eq⟩
  let G := X.filter fun A => withLetter A ∈ H
  have gsub : G ⊆ X := filter_subset _ _
  have gcard : G.card = H.card := by
    have eq : G.image withLetter = H := by
      ext M
      constructor
      · intro hn
        obtain ⟨A,ha,rfl⟩ := mem_image.mp hn
        exact (mem_filter.mp ha).2
      · intro hm
        obtain ⟨A,ha,rfl⟩ := cover (sub hm)
        exact mem_image.mpr ⟨A,mem_filter.mpr ⟨ha,hm⟩,rfl⟩
    rw [← eq,card_image_of_injective _ inj]
  have same (A B : Finset (↥Y)) :
      (withLetter A \ withLetter B).card = (A \ B).card := by
    have eq : withLetter A \ withLetter B = (A \ B).map e := by
      rw [Finset.map_sdiff]
      ext x
      by_cases h : x = j
      · simp only [insert_sdiff_insert, h, mem_sdiff, noJ, mem_insert, or_false,
          not_true_eq_false, and_self, not_false_eq_true, and_true, withLetter]
      simp only [insert_sdiff_insert, mem_sdiff, mem_map, Subtype.exists, mem_insert,
          h, false_or, not_exists, not_and, withLetter]
    rw [eq,card_map]
  have edges : (swapsOut X G).card ≤ (outgoing j r H).card := by
    apply card_le_card_of_injOn (fun p : Finset (↥Y) × Finset (↥Y) => (withLetter p.1,withLetter p.2))
    · intro p hp
      obtain ⟨hm,adj⟩ := mem_filter.mp hp
      obtain ⟨hA,hB⟩ := mem_product.mp hm
      obtain ⟨hBX,notG⟩ := mem_sdiff.mp hB
      have out : withLetter p.2 ∉ H := fun h => notG (mem_filter.mpr ⟨hBX,h⟩)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hA).2,
        mem_sdiff.mpr ⟨land hBX,out⟩⟩, (same _ _).trans adj⟩
    intro p _ q _ eq
    exact Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
  have h := johnson_bound cardY hr hrn G gsub
  rw [gcard] at h
  refine ⟨h.trans (Nat.mul_le_mul_left _ edges),?_⟩
  have le := card_le_card gsub
  rw [gcard,show X = powersetCard r univ from rfl,card_powersetCard,card_univ,cardY] at le
  exact le

end PrivateTags

namespace PrivateTags
open Finset

variable {n : ℕ}

/-- Letters taking a face outside the downwards closure of F. -/
def exits (F : Finset (Finset (Fin n))) (T : Finset (Fin n)) :=
  univ.filter fun b => ¬ ∃ M ∈ F, insert b T ⊆ M

private lemma exits_inf (F : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (h : ∃ M ∈ F, T ⊆ M) :
    exits F T = truncatedInf (F.image (fun M => Mᶜ)) Tᶜ := by
  obtain ⟨M, hM, hT⟩ := h
  have hc : Mᶜ ∈ F.image (fun N => Nᶜ) := mem_image.mpr ⟨M, hM, rfl⟩
  have hl : Mᶜ ≤ Tᶜ := compl_le_compl_iff_le.mpr hT
  rw [truncatedInf_of_mem ⟨Mᶜ, hc, hl⟩]
  apply le_antisymm
  · apply (le_inf'_iff _ _).mpr
    intro S hS
    obtain ⟨h, hle⟩ := mem_filter.mp hS
    obtain ⟨N, hN, rfl⟩ := mem_image.mp h
    intro b hb
    exact mem_compl.mpr (fun he => (mem_filter.mp hb).2
      ⟨N, hN, insert_subset he (compl_le_compl_iff_le.mp hle)⟩)
  · intro b hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨N, hN, hsub⟩
    have hc' : Nᶜ ∈ F.image (fun P => Pᶜ) := mem_image.mpr ⟨N, hN, rfl⟩
    have hl' : Nᶜ ≤ Tᶜ := compl_le_compl_iff_le.mpr (subset_insert _ _ |>.trans hsub)
    have hbc : b ∈ Nᶜ := inf'_le id (mem_filter.mpr ⟨hc',hl'⟩) hb
    exact mem_compl.mp hbc (hsub (mem_insert_self _ _))

private lemma boundary_denom (T : Finset (Fin n)) (ht : T ≠ univ) :
    (n : ℚ) * ((n-1).choose T.card : ℚ) =
      (Tᶜ.card : ℚ) * (n.choose Tᶜ.card : ℚ) := by
  have lt : T.card < n := by simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ T).mpr ht
  rw [card_compl, Fintype.card_fin, Nat.choose_symm lt.le]
  have e := Nat.choose_mul_succ_eq (n-1) T.card
  rw [show n-1+1 = n by omega] at e
  rw [mul_comm, mul_comm ((n-T.card : ℕ) : ℚ)]
  exact_mod_cast e

/-- Ahlswede–Zhang counts the edges from faces to nonfaces with their
Boolean lattice weights. -/
theorem boundary_sum (F : Finset (Finset (Fin n))) (hne : F.Nonempty) (hp : univ ∉ F) :
    (∑ T ∈ univ.filter (fun T => ∃ M ∈ F, T ⊆ M),
      (exits F T).card / ((n : ℚ) * ((n-1).choose T.card : ℚ))) = 1 := by
  let G := F.image (fun M => Mᶜ)
  have nonempty : G.Nonempty := hne.image _
  have proper : ∅ ∉ G := by
    intro he
    obtain ⟨M,hM,eq⟩ := mem_image.mp he
    exact hp ((compl_eq_empty_iff M).mp eq ▸ hM)
  have : Nonempty (Fin n) := by
    obtain ⟨M, hM⟩ := hne
    have lt : M.card < n := by
      simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr (fun e => hp (e ▸ hM))
    exact ⟨⟨0, by omega⟩⟩
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨fun S => Sᶜ, fun S => Sᶜ, compl_compl, compl_compl⟩
  rw [← AhlswedeZhang.infSum_eq_one nonempty proper, AhlswedeZhang.infSum,
    Fintype.card_fin, sum_filter]
  apply Fintype.sum_equiv e
  intro T
  change _ = (truncatedInf G Tᶜ).card / ((Tᶜ.card : ℚ) * (n.choose Tᶜ.card : ℚ))
  by_cases h : ∃ M ∈ F, T ⊆ M
  · have ht : T ≠ univ := by
      obtain ⟨M, hM, hT⟩ := h
      rintro rfl
      exact hp (Subset.antisymm (subset_univ M) hT ▸ hM)
    rw [if_pos h, exits_inf F T h, boundary_denom T ht]
  · have out : Tᶜ ∉ upperClosure G := by
      rintro ⟨S, hS, hle⟩
      obtain ⟨M,hM,rfl⟩ := mem_image.mp hS
      exact h ⟨M, hM, compl_le_compl_iff_le.mp hle⟩
    rw [if_neg h, truncatedInf_of_notMem out]
    simp

/-- All faces covered by just M have the same set of exiting letters. -/
theorem exits_private (F : Finset (Finset (Fin n))) (M T : Finset (Fin n))
    (hM : M ∈ F) (hT : T ⊆ M) (unique : ∀ N ∈ F, T ⊆ N → N = M) :
    exits F T = Mᶜ := by
  ext b
  rw [exits, mem_filter, mem_compl]
  refine ⟨fun h hb => h.2 ⟨M,hM,insert_subset hb hT⟩, fun h => ⟨mem_univ _, ?_⟩⟩
  rintro ⟨N, hN, hsub⟩
  have eq := unique N hN ((subset_insert _ _).trans hsub)
  exact h (eq ▸ hsub (mem_insert_self _ _))

theorem max_weight (F : Finset (Finset (Fin n)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (hp : univ ∉ F)
    (M : Finset (Fin n)) (hM : M ∈ F) :
    (exits F M).card / ((n : ℚ) * ((n-1).choose M.card : ℚ)) =
      1 / (n.choose M.card : ℚ) := by
  have ne : M ≠ univ := fun e => hp (e ▸ hM)
  have lt : M.card < n := by simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr ne
  rw [exits_private F M M hM Subset.rfl (fun N hN hs => (ha.eq hM hN hs).symm),
    boundary_denom M ne, card_compl, Fintype.card_fin, Nat.choose_symm lt.le]
  have pos : 0 < ((n-M.card : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  field_simp

theorem marked_weight (F : Finset (Finset (Fin n)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (hp : univ ∉ F)
    (M : Finset (Fin n)) (hM : M ∈ F) (j : Fin n) (hj : j ∈ M)
    (priv : ∀ N ∈ F, M.erase j ⊆ N → N = M) :
    (exits F M).card / ((n : ℚ) * ((n-1).choose M.card : ℚ)) +
      (exits F (M.erase j)).card / ((n : ℚ) * ((n-1).choose (M.erase j).card : ℚ)) =
      1 / ((n-1).choose (M.erase j).card : ℚ) := by
  have lt : M.card < n := by
    simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr (fun e => hp (e ▸ hM))
  have pM := card_pos.mpr (show M.Nonempty from ⟨j,hj⟩)
  rw [max_weight F ha hp M hM, exits_private F M _ hM (erase_subset _ _) priv,
    card_compl, Fintype.card_fin, card_erase_of_mem hj]
  have e := Nat.add_one_mul_choose_eq (n-1) (M.card-1)
  rw [show n-1+1 = n by omega, show M.card-1+1 = M.card by omega] at e
  have ee : (n : ℚ) * ((n-1).choose (M.card-1) : ℚ) =
      (n.choose M.card : ℚ) * M.card := by exact_mod_cast e
  have pn : (0 : ℚ) < n := Nat.cast_pos.mpr (by omega)
  have pp : 0 < (n.choose M.card : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos lt.le)
  have pq : 0 < ((n-1).choose (M.card-1) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Nat.cast_sub lt.le]
  field_simp
  linarith

end PrivateTags

namespace PrivateTags
open Finset

variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

/-- An outgoing swap from M to S is recorded by a free boundary edge (T,b)
and a letter c different from b. When c is outside T we can recover M
directly. When c lies inside T we recover the private face of M instead. -/
private def records (B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (j : Fin n) (M S T : Finset (Fin n)) (b c : Fin n) : Prop :=
  M ∈ B ∧ lab M = j ∧ c ≠ b ∧
  ((c ∉ T ∧ j ∈ T ∧ M = insert c T ∧ S = insert b T) ∨
   (c ∈ T ∧ j ∉ T ∧ M.erase j = insert b (T.erase c) ∧ S = insert j T))

private lemma record_unique (ok : labelsOk F B lab)
    {j k : Fin n} {M S N U T : Finset (Fin n)} {b c : Fin n}
    (p : records B lab j M S T b c) (q : records B lab k N U T b c) :
    j = k ∧ M = N ∧ S = U := by
  obtain ⟨hM, rfl, _, h|h⟩ := p <;> obtain ⟨hN, rfl, _, g|g⟩ := q
  · have eq := h.2.2.1.trans g.2.2.1.symm
    exact ⟨congrArg lab eq, eq, h.2.2.2.trans g.2.2.2.symm⟩
  · exact (h.1 g.1).elim
  · exact (g.1 h.1).elim
  · have priv : M.erase (lab M) ⊆ N := by
      rw [h.2.2.1, ← g.2.2.1]
      exact erase_subset _ _
    have eq := (ok.2 M hM).2 N (ok.1 hN) priv
    subst N
    exact ⟨rfl, rfl, h.2.2.2.trans g.2.2.2.symm⟩

private lemma not_maximum (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    {T M : Finset (Fin n)} {j : Fin n} (hm : M ∈ F) (sub : T ⊆ M)
    (inside : j ∈ M) (outside : j ∉ T) : T ∉ F := by
  intro ht
  exact outside ((ha.eq ht hm sub).symm ▸ inside)

/-- Write two adjacent words as their common part plus the two swapped letters. -/
private lemma swap_parts {M S : Finset (Fin n)} {r : ℕ}
    (cm : M.card = r+1) (cs : S.card = r+1) (adj : (M \ S).card = 1) :
    ∃ (T : Finset (Fin n)) (a b : Fin n),
      T.card = r ∧ a ∉ T ∧ b ∉ T ∧ a ≠ b ∧ a ∉ S ∧ b ∉ M ∧
      M = insert a T ∧ S = insert b T := by
  obtain ⟨a, ha⟩ := card_eq_one.mp adj
  obtain ⟨b, hb⟩ := card_eq_one.mp ((card_sdiff_comm (cm.trans cs.symm)).symm.trans adj)
  have ⟨am, as'⟩ := mem_sdiff.mp (show a ∈ M \ S by rw [ha]; simp only [mem_singleton])
  have ⟨bs, bm⟩ := mem_sdiff.mp (show b ∈ S \ M by rw [hb]; simp only [mem_singleton])
  have bt : b ∉ M.erase a := fun h => bm (mem_erase.mp h).2
  have ct : (M.erase a).card = r := by rw [card_erase_of_mem am, cm]; omega
  refine ⟨M.erase a, a, b, ct, notMem_erase _ _, bt, fun e => bm (e ▸ am),
    as', bm, (insert_erase am).symm, ?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset bs ?_)
  · rw [cs, card_insert_of_notMem bt, ct]
  intro x hx
  obtain ⟨ne, mem⟩ := mem_erase.mp hx
  by_contra miss
  have h := mem_sdiff.mpr ⟨mem, miss⟩
  rw [ha] at h
  exact ne (mem_singleton.mp h)

set_option maxHeartbeats 600000 in
/-- Test whether the swapped word S is still a face. In either case
we obtain an exit of a free face on layer r. -/
private lemma record_exists (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) {j : Fin n} {r : ℕ} {M S : Finset (Fin n)}
    (hs : (M,S) ∈ outgoing j r (marked B lab j r)) :
    ∃ T ∈ freeFaces F B lab, T.card = r ∧
      ∃ b ∈ exits F T, ∃ c, records B lab j M S T b c := by
  obtain ⟨hpair, adj⟩ := mem_filter.mp hs
  obtain ⟨hM, hS⟩ := mem_product.mp hpair
  obtain ⟨hm, lj, cm⟩ := mem_filter.mp hM
  obtain ⟨layer, miss⟩ := mem_sdiff.mp hS
  obtain ⟨_, js, cs⟩ := mem_filter.mp layer
  change M ∈ B at hm
  change lab M = j at lj
  change M.card = r + 1 at cm
  change j ∈ S at js
  change S.card = r + 1 at cs
  have mf := ok.1 hm
  have ⟨jm, priv⟩ := ok.2 M hm
  rw [lj] at jm priv
  obtain ⟨T, a, b, ct, at', bt, ab, as', bm, em, es⟩ := swap_parts cm cs adj
  have aj : a ≠ j := fun e => as' (e.symm ▸ js)
  have bj : b ≠ j := fun e => bm (e.symm ▸ jm)
  have jt : j ∈ T := by
    rw [em] at jm
    exact (mem_insert.mp jm).resolve_left (Ne.symm aj)
  by_cases face : ∃ W ∈ F, S ⊆ W
  · obtain ⟨W, hw, sw⟩ := face
    have uw : S.erase j ⊆ W := (erase_subset _ _).trans sw
    have bu : b ∈ S.erase j := mem_erase.mpr ⟨bj, by rw [es]; simp only [mem_insert, true_or]⟩
    have cu : (S.erase j).card = r := by rw [card_erase_of_mem js, cs]; omega
    have recov : M.erase j = insert a ((S.erase j).erase b) := by
      have bt' : b ∉ T.erase j := fun h => bt (mem_erase.mp h).2
      rw [em, es, erase_insert_of_ne aj, erase_insert_of_ne bj, erase_insert bt']
    refine ⟨S.erase j, mem_filter.mpr ⟨mem_univ _, ⟨W, hw, uw⟩,
      not_maximum ha hw uw (sw js) (notMem_erase _ _), ?_⟩, cu,
      a, mem_filter.mpr ⟨mem_univ _, ?_⟩, b, hm, lj, Ne.symm ab,
      .inr ⟨bu, notMem_erase _ _, recov, (insert_erase js).symm⟩⟩
    · intro N hn eq
      have hwN : W = N := (ok.2 N hn).2 W hw (eq ▸ uw)
      subst W
      have cn : (N.erase (lab N)).card = N.card - 1 :=
        card_erase_of_mem (ok.2 N hn).1
      have size := congrArg Finset.card eq
      have sn : S = N := eq_of_subset_of_card_le sw (by omega)
      subst N
      have jl := (erase_inj S js).mp eq
      exact miss (mem_filter.mpr ⟨hn, jl.symm, cs⟩)
    · rintro ⟨N, hn, hsub⟩
      have hin : M.erase j ⊆ N := by
        rw [recov]
        exact (insert_subset (mem_insert_self _ _)
          ((erase_subset _ _).trans (subset_insert _ _))).trans hsub
      have eq := priv N hn hin
      exact bm (eq ▸ hsub (mem_insert_of_mem bu))
  · have tm : T ⊆ M := by rw [em]; exact subset_insert _ _
    refine ⟨T, mem_filter.mpr ⟨mem_univ _, ⟨M, mf, tm⟩,
      not_maximum ha mf tm (by rw [em]; exact mem_insert_self _ _) at', ?_⟩, ct,
      b, mem_filter.mpr ⟨mem_univ _, by rwa [← es]⟩, a, hm, lj, ab,
      .inl ⟨at', jt, em, es⟩⟩
    intro N hn eq
    have mn : M = N := (ok.2 N hn).2 M mf (eq ▸ tm)
    subst N
    rw [lj] at eq
    exact (notMem_erase j M) (eq ▸ jt)


private lemma allocate {α β : Type} {s : Finset α} {t : Finset β} (R : α → β → Prop)
    (exists_record : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (unique : ∀ a a' b, R a b → R a' b → a = a') : s.card ≤ t.card := by
  let f : s → t := fun a =>
    ⟨(exists_record _ a.property).choose, (exists_record _ a.property).choose_spec.1⟩
  have hf (a : s) : R a (f a) := (exists_record _ a.property).choose_spec.2
  apply card_le_card_of_injective (f := f)
  intro a a' eq
  apply Subtype.ext
  exact unique a a' (f a') (by rw [← eq]; exact hf a) (hf a')

/-- Each directed swap receives a distinct record in the sum of the
allowed letter sets over all free boundary edges at this rank. -/
private lemma record_bound (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (r : ℕ) (J : Finset (Fin n))
    (K : Finset (Fin n) → Fin n → Finset (Fin n)) (d : ℕ)
    (letters : ∀ j ∈ J, ∀ T b c, c ≠ b → (c ∈ T ↔ j ∉ T) → c ∈ K T b)
    (size : ∀ T ∈ freeFaces F B lab, T.card = r → ∀ b ∈ exits F T, (K T b).card ≤ d) :
    (∑ j ∈ J, (outgoing j r (marked B lab j r)).card) ≤
      d * (∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card) := by
  let H := (freeFaces F B lab).filter (fun T => T.card = r)
  let src := J.sigma (α := fun _ => Finset (Fin n) × Finset (Fin n))
    (fun j => outgoing j r (marked B lab j r))
  let dst := H.sigma (α := fun _ => Σ _ : Fin n, Fin n)
    (fun T => (exits F T).sigma (α := fun _ => Fin n) (K T))
  have le : src.card ≤ dst.card := by
    refine allocate (fun e x => records B lab e.1 e.2.1 e.2.2 x.1 x.2.1 x.2.2) ?_ ?_
    · rintro ⟨j, M, S⟩ he
      obtain ⟨hj, hs⟩ := mem_sigma.mp he
      obtain ⟨T, ht, ct, b, hb, c, hrec⟩ := record_exists ha ok hs
      have side : c ∈ T ↔ j ∉ T := by
        rcases hrec.2.2.2 with h|h
        · exact ⟨fun h' => (h.1 h').elim, fun h' => (h' h.2.1).elim⟩
        · exact ⟨fun _ => h.2.1, fun _ => h.1⟩
      have hc := letters j hj T b c hrec.2.2.1 side
      exact ⟨⟨T, b, c⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨ht,ct⟩,
        mem_sigma.mpr ⟨hb,hc⟩⟩, hrec⟩
    · rintro ⟨j,M,S⟩ ⟨k,N,U⟩ ⟨T,b,c⟩ h₁ h₂
      obtain ⟨ej, em, es⟩ := record_unique ok h₁ h₂
      change j = k at ej
      change M = N at em
      change S = U at es
      rw [ej,em,es]
  rw [← card_sigma]
  refine le.trans ?_
  dsimp only [dst, H]
  rw [card_sigma, mul_sum]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨ht, ct⟩ := mem_filter.mp hT
  rw [card_sigma]
  calc
    _ ≤ ∑ _b ∈ exits F T, d := sum_le_sum (size T ht ct)
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl), mul_comm]

/-- At fixed label j the two kinds of records use disjoint sets of
boundary edges, according to whether the lower endpoint contains j. -/
theorem charge_class (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r : ℕ) (_hr : r ≤ n-1) :
    (outgoing j r (marked B lab j r)).card ≤ max r (n-1-r) *
      (∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card) := by
  let K (T : Finset (Fin n)) (b : Fin n) := if j ∈ T then (insert b T)ᶜ else T
  rw [← sum_singleton (a := j) (f := fun k => (outgoing k r (marked B lab k r)).card)]
  refine record_bound ha ok r {j} K _ ?_ ?_
  · intro k hk T b c ne side
    have eq := mem_singleton.mp hk
    subst k
    unfold K
    split
    · rename_i h
      exact mem_compl.mpr (fun hin => (mem_insert.mp hin).elim ne (fun he => side.mp he h))
    · rename_i h
      exact side.mpr h
  · intro T ht ct b hb
    unfold K
    split
    · have nb : b ∉ T := by
        intro hin
        obtain ⟨M, hm, sub⟩ := (mem_filter.mp ht).2.1
        exact (mem_filter.mp hb).2 ⟨M, hm, insert_subset (sub hin) sub⟩
      rw [card_compl, Fintype.card_fin, card_insert_of_notMem nb, ct]
      omega
    · rw [ct]
      exact Nat.le_max_left _ _

/-- Across all labels, c may be any letter except the exiting letter b. -/
theorem charge_total (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (r : ℕ) (_hr : r ≤ n-1) :
    (∑ j, (outgoing j r (marked B lab j r)).card) ≤ (n-1) *
      (∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card) := by
  refine record_bound ha ok r univ (fun _ b => univ.erase b) _ ?_ ?_
  · intro j hj T b c ne _
    exact mem_erase.mpr ⟨ne, mem_univ _⟩
  · intro T ht ct b hb
    rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

/-- Central ranks on the ground set with one distinguished letter removed. -/
def I (n : ℕ) : Finset ℕ :=
  (range n).filter fun r => r ≤ n-1-r+1 ∧ n-1-r ≤ r+1

/-- Boundary mass remaining after the basic contributions of marked and
unmarked maximal words have been charged. -/
def L (F B : Finset (Finset (Fin n))) : ℚ :=
  ((n-1).choose ((n-1)/2) : ℚ) - B.card -
    (if n = 9 then 5/9 else 1/2) * ((F.card : ℚ) - B.card)

private def charge (F : Finset (Finset (Fin n))) (T : Finset (Fin n)) : ℚ :=
  ((n-1).choose ((n-1)/2) : ℚ) *
    ((exits F T).card / ((n : ℚ) * ((n-1).choose T.card : ℚ)))

private theorem small_rank (n a : ℕ) (ha : a < (n-1)/2) :
    (n-1).choose a * (n/2+1) ≤ (n-1).choose ((n-1)/2) * (n/2) := by
  have first : (n-1).choose a * (a+1+1) ≤ (n-1).choose ((n-1)/2) * (a+1) := by
    calc
      _ ≤ (n-1).choose a * (n-1-a) := Nat.mul_le_mul_left _ (by omega)
      _ = (n-1).choose (a+1) * (a+1) := (Nat.choose_succ_right_eq _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_middle _ _)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ n/2 by omega)
  rw [hd, show a+1+d+1 = a+1+1+d by omega, Nat.mul_add _ _ d, Nat.mul_add _ _ d]
  exact add_le_add first (Nat.mul_le_mul_right _ (Nat.choose_le_middle _ _))

/-- The gap to the middle binomial coefficient pays at least 1/K outside I. -/
private theorem off_center (hn : 9 ≤ n) {a : ℕ} (ha : a < n) (ho : a ∉ I n) :
    1 + 1 / ((n/2 : ℕ) : ℚ) ≤
      ((n-1).choose ((n-1)/2) : ℚ) / ((n-1).choose a : ℚ) := by
  have hb : (n-1).choose a * (n/2+1) ≤ (n-1).choose ((n-1)/2) * (n/2) := by
    simp only [I, mem_filter, mem_range, ha, true_and] at ho
    by_cases h : a < (n-1)/2
    · exact small_rank n a h
    · rw [← Nat.choose_symm (show a ≤ n-1 by omega)]
      exact small_rank n _ (by omega)
  have hc : 0 < ((n-1).choose a : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hk : 0 < ((n/2 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hq : ((n-1).choose a : ℚ) * (((n/2 : ℕ) : ℚ) + 1) ≤
      ((n-1).choose ((n-1)/2) : ℚ) * ((n/2 : ℕ) : ℚ) := by exact_mod_cast hb
  field_simp
  linarith

private theorem unmarked_ratio (hn : 9 ≤ n) {a : ℕ} (ha : a ≤ n) :
    (if n = 9 then 5/9 else 1/2 : ℚ) ≤
      ((n-1).choose ((n-1)/2) : ℚ) / (n.choose a : ℚ) := by
  have hc : 0 < (n.choose a : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  rw [le_div_iff₀ hc]
  split_ifs with h
  · subst n
    have hh : ((9 : ℕ).choose a : ℚ) ≤ 126 := by
      exact_mod_cast (Nat.choose_le_middle a 9).trans (show (9:ℕ).choose (9/2) ≤ 126 by decide)
    rw [show (9-1 : ℕ).choose ((9-1)/2) = 70 by decide]
    linarith
  · have hb : n.choose a ≤ 2 * (n-1).choose ((n-1)/2) := by
      have eq : n.choose (n/2) =
          (n-1).choose (n/2-1) + (n-1).choose (n/2) := by
        have h' := Nat.choose_succ_succ' (n-1) (n/2-1)
        rw [show n-1+1 = n by omega, show n/2-1+1 = n/2 by omega] at h'
        exact h'
      rw [two_mul]
      exact (Nat.choose_le_middle a n).trans (eq.le.trans
        (add_le_add (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)))
    have hh : (n.choose a : ℚ) ≤ 2 * ((n-1).choose ((n-1)/2) : ℚ) := by
      exact_mod_cast hb
    linarith

private theorem no_full (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) : univ ∉ F := by
  intro hall
  apply not_le_of_gt hm
  exact card_le_one.mpr fun A hA D hD =>
    (ha.eq hA hall (subset_univ A)).trans (ha.eq hD hall (subset_univ D)).symm

/-- Deleting the chosen letter is injective on the marked words and never
produces a maximal word. These are precisely the extra faces charged to B. -/
private theorem decompose (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    (∑ T ∈ freeFaces F B lab, charge F T) +
      ((∑ M ∈ F \ B, charge F M) +
       ∑ M ∈ B, (charge F M + charge F (M.erase (lab M)))) =
      ((n-1).choose ((n-1)/2) : ℚ) := by
  let D (M : Finset (Fin n)) := M.erase (lab M)
  let H := univ.filter (fun T => ∃ M ∈ F, T ⊆ M)
  have hinj : Set.InjOn D B := by
    intro M hM N hN h
    apply ((ok.2 M hM).2 N (ok.1 hN) _).symm
    change D M ⊆ N
    rw [h]
    exact erase_subset _ _
  have hdis : Disjoint F (B.image D) := by
    refine disjoint_left.mpr ?_
    intro T ht hd
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hd
    exact (erase_ne_self.mpr (ok.2 M hM).1)
      (ha.eq ht (ok.1 hM) (erase_subset _ _))
  have hs : F ∪ B.image D ⊆ H := by
    intro T ht
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp ht with h|h
    · exact ⟨T, h, Subset.rfl⟩
    · obtain ⟨M, hM, rfl⟩ := mem_image.mp h
      exact ⟨M, ok.1 hM, erase_subset _ _⟩
  have he : H \ (F ∪ B.image D) = freeFaces F B lab := by
    ext T
    simp only [mem_sdiff, H, mem_filter, mem_univ, true_and, mem_union, mem_image,
      not_or, not_exists, not_and, D, freeFaces]
    simp only [ne_eq, eq_comm]
  have hw : (∑ T ∈ H, charge F T) = ((n-1).choose ((n-1)/2) : ℚ) := by
    unfold charge H
    rw [← mul_sum, boundary_sum F (card_pos.mp (by omega)) (no_full ha hm), mul_one]
  have sp := sum_sdiff (f := charge F) hs
  rw [he, sum_union hdis, sum_image hinj, ← sum_sdiff (f := charge F) ok.1, hw,
    add_assoc (∑ M ∈ F \ B, charge F M), ← sum_add_distrib] at sp
  exact sp

/-- Regroup the central marked words by rank and label. -/
theorem marked_count (ok : labelsOk F B lab) :
    (∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) =
      ((B.filter fun M => M.card - 1 ∈ I n).card : ℚ) := by
  calc
    _ = ∑ r ∈ I n, ∑ M ∈ B.filter (fun M => M.card - 1 = r), (1 : ℚ) := by
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_fiberwise _ lab (fun _ => (1 : ℚ))]
      refine sum_congr rfl fun j _ => ?_
      have he : marked B lab j r =
          (B.filter fun M => M.card - 1 = r).filter (fun M => lab M = j) := by
        ext M
        simp only [marked, mem_filter]
        by_cases h : M ∈ B
        · have pos := card_pos.mpr (show M.Nonempty from ⟨_, (ok.2 M h).1⟩)
          have iff : M.card - 1 = r ↔ M.card = r+1 := by omega
          simp only [iff, h, true_and, and_comm]
        · simp only [h, false_and]
      rw [he, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter B (I n) (fun M => M.card - 1) (fun _ => (1 : ℚ)),
        sum_const, nsmul_eq_mul, mul_one]

set_option maxHeartbeats 600000 in
private theorem pay_unmarked (hn : 9 ≤ n)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    (if n = 9 then 5/9 else 1/2 : ℚ) * ((F.card : ℚ) - B.card) ≤
      ∑ M ∈ F \ B, charge F M := by
  calc
    _ = ∑ _M ∈ F \ B, (if n = 9 then 5/9 else 1/2 : ℚ) := by
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset ok.1, Nat.cast_sub (card_le_card ok.1),
        mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun M hM => ?_
      rw [charge, max_weight F ha (no_full ha hm) M (mem_sdiff.mp hM).1,
        ← mul_div_assoc, mul_one]
      exact unmarked_ratio hn (by simpa only [Fintype.card_fin] using card_le_univ M)

set_option maxHeartbeats 600000 in
private theorem pay_marked (hn : 9 ≤ n)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    (B.card : ℚ) + ((B.card : ℚ) - ∑ r ∈ I n, ∑ j : Fin n,
      ((marked B lab j r).card : ℚ)) / ((n/2 : ℕ) : ℚ) ≤
      ∑ M ∈ B, (charge F M + charge F (M.erase (lab M))) := by
  rw [marked_count ok]
  calc
    _ = ∑ M ∈ B, (1 + (1 - (if M.card - 1 ∈ I n then 1 else 0 : ℚ)) /
        ((n/2 : ℕ) : ℚ)) := by
      simp only [div_eq_mul_inv, sum_add_distrib, ← sum_mul, sum_sub_distrib,
        ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun M hM => ?_
      obtain ⟨hj, hp⟩ := ok.2 M hM
      have lt : M.card < n := by
        simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr
          (fun e => no_full ha hm (e ▸ ok.1 hM))
      rw [charge, charge, ← mul_add, marked_weight F ha (no_full ha hm) M (ok.1 hM)
        (lab M) hj hp, card_erase_of_mem hj, ← mul_div_assoc, mul_one]
      split_ifs with h
      · rw [sub_self, zero_div, add_zero]
        have hc : 0 < ((n-1).choose (M.card-1) : ℚ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        rw [le_div_iff₀ hc, one_mul]
        exact_mod_cast Nat.choose_le_middle (M.card-1) (n-1)
      · rw [sub_zero]
        exact off_center hn (by omega) h

set_option maxHeartbeats 600000 in
private theorem pay_free (hn : 7 ≤ n) (F B : Finset (Finset (Fin n)))
    (lab : Finset (Fin n) → Fin n) :
    (∑ r ∈ I n, ((∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r),
        (exits F T).card : ℕ) : ℚ) / (n : ℚ)) ≤
      ∑ T ∈ freeFaces F B lab, charge F T := by
  let G := freeFaces F B lab
  calc
    _ = ∑ r ∈ I n, ∑ T ∈ G.filter (fun T => T.card = r), ((exits F T).card : ℚ) / n := by
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.cast_sum]
      simp only [G, div_eq_mul_inv, sum_mul]
    _ = ∑ T ∈ G.filter (fun T => T.card ∈ I n), ((exits F T).card : ℚ) / n :=
      sum_fiberwise_eq_sum_filter G (I n) Finset.card (fun T => ((exits F T).card : ℚ) / n)
    _ ≤ ∑ T ∈ G.filter (fun T => T.card ∈ I n), charge F T := by
      refine sum_le_sum fun T hT => ?_
      have ht : T.card < n := mem_range.mp (mem_filter.mp (mem_filter.mp hT).2).1
      have hc : 0 < ((n-1).choose T.card : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hp : (0 : ℚ) < n := Nat.cast_pos.mpr (by omega)
      have hr : ((n-1).choose T.card : ℚ) ≤ ((n-1).choose ((n-1)/2) : ℚ) := by
        exact_mod_cast Nat.choose_le_middle T.card (n-1)
      rw [charge, ← mul_div_assoc]
      field_simp
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℚ) (exits F T).card)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by
      unfold charge
      positivity

/-- The Ahlswede–Zhang identity pays for the basic charges, the central free
boundary and a surcharge of 1/K for every noncentral marked word. -/
theorem ledger_nat (hn : 9 ≤ n)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    0 ≤ L F B ∧
    (∑ r ∈ I n, ((∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r),
        (exits F T).card : ℕ) : ℚ) / (n : ℚ)) +
      ((B.card : ℚ) - ∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) /
        ((n/2 : ℕ) : ℚ) ≤ L F B := by
  have hd := decompose ha hm ok
  have hf := pay_free (by omega) F B lab
  have hu := pay_unmarked hn ha hm ok
  have hb := pay_marked hn ha hm ok
  have hnon : 0 ≤ ((B.card : ℚ) - ∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) /
      ((n/2 : ℕ) : ℚ) := by
    rw [marked_count ok]
    refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hpos : 0 ≤ ∑ T ∈ freeFaces F B lab, charge F T := by
    refine sum_nonneg fun _ _ => ?_
    unfold charge
    positivity
  unfold L
  constructor <;> linarith

end PrivateTags

namespace PrivateTags

set_option maxHeartbeats 600000 in
/-- Starting at ten letters, the middle layer dominates this quadratic. -/
private lemma large_middle (m : ℕ) (hm : 10 ≤ m) :
    5 * m^2 ≤ 2 * m.choose (m/2) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have step : 3 * m.choose (m/2) ≤ 2 * (m+1).choose ((m+1)/2) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < m/2+1 by omega)
      have lo := Nat.mul_le_mul_left (m.choose (m/2))
        (show 3 * (m/2+1) ≤ 2 * (m+1) by omega)
      have hi := Nat.mul_le_mul_right (m/2+1) (Nat.choose_le_middle (m/2+1) (m+1))
      linarith only [lo, hi, Nat.add_one_mul_choose_eq m (m/2)]
    nlinarith [Nat.mul_le_mul_left m hm]

theorem room (n : ℕ) (hn : 9 ≤ n) :
    (2*(n : ℚ) + ((n/2 : ℕ) : ℚ)) *
        (if n=9 then 23/9 else ((n : ℚ)-3)/2) <
      ((n-1).choose ((n-1)/2) : ℚ) - ((n : ℚ)-2) := by
  by_cases n9 : n = 9
  · subst n9
    norm_num [show (8 : ℕ).choose 4 = 70 by decide]
  by_cases n10 : n = 10
  · subst n10
    norm_num [show (9 : ℕ).choose 4 = 126 by decide]
  rw [if_neg n9]
  have low : (9 : ℚ) ≤ n := by exact_mod_cast hn
  have div : ((n/2 : ℕ) : ℚ) ≤ n := by exact_mod_cast (show n/2 ≤ n by omega)
  have bound : 5 * ((n : ℚ)-1)^2 ≤ 2 * ((n-1).choose ((n-1)/2) : ℚ) := by
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub (show 1 ≤ n by omega)]
    exact_mod_cast large_middle (n-1) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right div (show (0 : ℚ) ≤ n-3 by linarith)]


set_option maxHeartbeats 600000 in
/-- The two losses in the lower bound for the class size can be paid
from the same binomial estimate. Here m=n-1, l=s-1, k=⌊n/2⌋, t=n-3. -/
private lemma margin (n m l k t W a d e : ℕ)
    (pm : 0 < m) (pl : 0 < l) (mn : m ≤ n) (kk : 5 ≤ k)
    (km : k ≤ m) (kl : 2*k ≤ 3*l) (small : n*t < m^2)
    (mid : 5*m^2 ≤ 2*W) (size : m*W ≤ m*a + 2*d)
    (budget : 2*d + n*k*e ≤ n*k*t) : 5*l*e + 2*d < l*a := by
  have se : 5*m*l ≤ n*k*(m+l) := by
    have low : 5*m ≤ n*k := by rw [mul_comm]; exact Nat.mul_le_mul mn kk
    exact Nat.mul_le_mul low (by omega)
  have cost : 2*k*(m+l) ≤ 5*m*l := by
    linarith only [Nat.mul_le_mul_right m kl, Nat.mul_le_mul_right l km]
  have room' : n*k*t*(m+l) < W*m*l := by
    have pos : 0 < 5*m*l := by positivity
    linarith only [Nat.mul_le_mul_left (n*t) cost, Nat.mul_lt_mul_of_pos_right small pos,
      Nat.mul_le_mul_right (m*l) mid]
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  linarith only [room', Nat.mul_le_mul_right (m+l) budget,
    Nat.mul_le_mul_right e se, Nat.mul_le_mul_right l size]

theorem affordable (n r s a d e : ℕ) (hn : 9 ≤ n) (dim : n = r+s+1)
    (c1 : r ≤ s+1) (c2 : s ≤ r+1)
    (half : (n-1)*((n-1).choose ((n-1)/2) - a) ≤ 2*d)
    (cap : (d : ℚ) ≤ n * ((n/2 : ℕ) : ℚ) *
      ((if n=9 then 23/9 else ((n : ℚ)-3)/2) - (e : ℚ)/2)) :
    5*(r+1)*(s-1)*e + (5*(r+1)-4*s+4)*d < (5*(r+1)-4*s)*(s-1)*a := by
  by_cases n9 : n = 9
  · subst n9
    have cost : d + 18*e ≤ 92 := by
      have h : (d : ℚ) + 18*e ≤ 92 := by norm_num at cap; linarith
      exact_mod_cast h
    rw [show r=4 by omega, show s=4 by omega]
    norm_num [show (8 : ℕ).choose 4 = 70 by decide] at half ⊢
    omega
  by_cases n10 : n = 10
  · subst n10
    have cost : d + 25*e ≤ 175 := by
      have h : (d : ℚ) + 25*e ≤ 175 := by norm_num at cap; linarith
      exact_mod_cast h
    norm_num [show (9 : ℕ).choose 4 = 126 by decide] at half
    rcases (show r=4 ∧ s=5 ∨ r=5 ∧ s=4 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num <;> omega
  have budget : 2*d + n*(n/2)*e ≤ n*(n/2)*(n-3) := by
    have h : 2*(d : ℚ) + n*((n/2 : ℕ) : ℚ)*e ≤ n*((n/2 : ℕ) : ℚ)*((n-3 : ℕ) : ℚ) := by
      rw [if_neg n9] at cap
      rw [Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_ofNat]
      linarith only [cap]
    exact_mod_cast h
  have small : n*(n-3) < (n-1)^2 := by
    have a1 : n = (n-3)+3 := by omega
    have a2 : n-1 = (n-3)+2 := by omega
    rw [a2]
    conv_lhs => lhs; rw [a1]
    nlinarith
  rw [Nat.mul_sub] at half
  have paid := margin n (n-1) (s-1) (n/2) (n-3) ((n-1).choose ((n-1)/2)) a d e
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) small
    (large_middle _ (by omega)) (by omega) budget
  let C := 5*(r+1)-4*s
  have pos : 0 < C := by unfold C; omega
  have ce : 5*(r+1) ≤ C*5 := by unfold C; omega
  have cd : C+4 ≤ C*2 := by unfold C; omega
  linarith only [Nat.mul_lt_mul_of_pos_left paid pos,
    Nat.mul_le_mul_right ((s-1)*e) ce, Nat.mul_le_mul_right d cd]

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

private def freeCount (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (r : ℕ) := ∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card

private def limitMass (n : ℕ) : ℚ := if n = 9 then 23/9 else ((n:ℚ)-3)/2

private lemma center_facts (hn : 9 ≤ n) {r : ℕ} (h : r ∈ I n) :
    0 < r ∧ r < n-1 ∧ 4 ≤ n-1-r ∧ r ≤ n-1-r+1 ∧ n-1-r ≤ r+1 ∧
    max r (n-1-r) = n/2 ∧ (n-1).choose r = (n-1).choose ((n-1)/2) := by
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp h
  have := mem_range.mp hl
  refine ⟨by omega,by omega,by omega,ha,hb,by omega,?_⟩
  rcases show r = (n-1)/2 ∨ n-1-r = (n-1)/2 by omega with he|he
  · rw [he]
  · rw [← he,Nat.choose_symm (show r ≤ n-1 by omega)]

private lemma minority (w a d m : ℕ) (hw : 0 < w) (ha : 2*a ≤ w)
    (bound : m*a*(w-a) ≤ w*d) : m*a ≤ 2*d := by
  apply Nat.le_of_mul_le_mul_right _ hw
  have := Nat.mul_le_mul_left (m*a) (show w ≤ 2*(w-a) by omega)
  linarith only [this,bound]

private lemma majority (w a d m : ℕ) (hw : 0 < w) (ha : w < 2*a)
    (bound : m*a*(w-a) ≤ w*d) : m*(w-a) ≤ 2*d := by
  apply Nat.le_of_mul_le_mul_right _ hw
  have := Nat.mul_le_mul_left (m*(w-a)) ha.le
  linarith only [this,bound]

set_option maxHeartbeats 600000 in
private lemma small_layers (hn : 9 ≤ n)
    (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab)
    (small : ∀ r ∈ I n, ∀ j : Fin n,
      2 * (marked B lab j r).card ≤ (n-1).choose ((n-1)/2)) :
    (∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) ≤
      2 * (n:ℚ) * (∑ r ∈ I n, (freeCount F B lab r : ℚ) / (n:ℚ)) := by
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨pos,lt,_,_,_,_,eq⟩ := center_facts hn hr
  have count : (∑ j, (marked B lab j r).card) ≤ 2 * freeCount F B lab r := by
    have single (j : Fin n) (_ : j ∈ univ) :
        (n-1) * (marked B lab j r).card ≤
         2 * (outgoing j r (marked B lab j r)).card := by
      refine minority ((n-1).choose r) _ _ _ (Nat.choose_pos lt.le) ?_
        (layer_bound j r pos lt _ (marked_sub ok)).1
      rw [eq]
      exact small r hr j
    have total := sum_le_sum single
    rw [← mul_sum, ← mul_sum] at total
    have ub := charge_total anti ok r lt.le
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n-1 by omega)
    rw [mul_left_comm]
    exact total.trans (Nat.mul_le_mul_left _ ub)
  rw [mul_assoc, mul_div_cancel₀ _ (show (n:ℚ) ≠ 0 by positivity)]
  exact_mod_cast count

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

set_option maxHeartbeats 600000 in
private lemma budget (hn : 9 ≤ n) {e : ℕ} (size : F.card = (n-1).choose ((n-1)/2) + e + 1)
    (many : (n-1).choose ((n-1)/2) < B.card + (n-1)) :
    L F B ≤ limitMass n - (e:ℚ)/2 := by
  have b : ((n-1).choose ((n-1)/2) : ℚ) + 2 ≤ B.card + (n : ℚ) := by
    exact_mod_cast (show (n-1).choose ((n-1)/2) + 2 ≤ B.card + n by omega)
  have f : (F.card : ℚ) = (n-1).choose ((n-1)/2) + (e:ℚ) + 1 := by exact_mod_cast size
  unfold L limitMass
  split
  · next he =>
    have ne : (n:ℚ) = 9 := by exact_mod_cast he
    linarith [(Nat.cast_nonneg (α := ℚ) e)]
  · linarith

private lemma center_count (_hn : 9 ≤ n) (ok : labelsOk F B lab) :
    0 ≤ ((B.card : ℚ) - ∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)) /
       ((n/2 : ℕ):ℚ) := by
  rw [marked_count ok]
  exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_filter_le _ _))) (Nat.cast_nonneg _)

set_option maxHeartbeats 600000 in
/-- If no class occupies a majority of its central layer, the outgoing
swaps and the off-center words together consume too much boundary mass. -/
private lemma large_class (hn : 9 ≤ n)
    (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab)
    (gap : (2*(n:ℚ) + ((n/2:ℕ):ℚ)) * L F B < B.card) :
    ∃ r ∈ I n, ∃ j : Fin n, (n-1).choose ((n-1)/2) < 2*(marked B lab j r).card := by
  by_contra no
  have small : ∀ r ∈ I n, ∀ j : Fin n,
      2 * (marked B lab j r).card ≤ (n-1).choose ((n-1)/2) :=
    fun r hr j => le_of_not_gt fun h => no ⟨r, hr, j, h⟩
  let X := ∑ r ∈ I n, (freeCount F B lab r : ℚ) / (n:ℚ)
  let Y := ∑ r ∈ I n, ∑ j : Fin n, ((marked B lab j r).card : ℚ)
  have hY : Y ≤ 2*(n:ℚ)*X := small_layers hn anti ok small
  have hX : 0 ≤ X := sum_nonneg fun _ _ => by positivity
  have k : (0:ℚ) < ((n/2:ℕ):ℚ) := Nat.cast_pos.mpr (by omega)
  have h : X + ((B.card:ℚ)-Y) / ((n/2:ℕ):ℚ) ≤ L F B := (ledger_nat hn anti hm ok).2
  have h1 : X ≤ L F B := (le_add_of_nonneg_right (center_count hn ok)).trans h
  have h2 := (div_le_iff₀ k).mp ((le_add_of_nonneg_left hX).trans h)
  linarith only [gap, hY, h2, mul_le_mul_of_nonneg_left h1 (show (0:ℚ) ≤ 2*n by positivity)]

set_option maxHeartbeats 600000 in
private lemma class_cost (hn : 9 ≤ n)
    (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) {r : ℕ} (hr : r ∈ I n) (j : Fin n) :
    ((outgoing j r (marked B lab j r)).card : ℚ) ≤
      (n : ℚ) * ((n/2:ℕ):ℚ) * L F B := by
  have paid : (freeCount F B lab r : ℚ)/(n:ℚ) ≤ L F B := by
    have hu := (ledger_nat hn anti hm ok).2
    exact (single_le_sum (f := fun t => (freeCount F B lab t : ℚ)/(n:ℚ))
      (fun _ _ => by positivity) hr).trans ((le_add_of_nonneg_right (center_count hn ok)).trans hu)
  obtain ⟨_,lt,_,_,_,hk,_⟩ := center_facts hn hr
  have db := charge_class anti ok j r lt.le
  rw [hk] at db
  calc
    _ ≤ ((n/2 : ℕ):ℚ) * (freeCount F B lab r:ℚ) := by exact_mod_cast db
    _ ≤ ((n/2 : ℕ):ℚ) * (L F B * (n:ℚ)) := by
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp paid) (by positivity)
    _ = _ := by ring

end PrivateTags

namespace PrivateTags
open Finset

theorem large_case {n : ℕ} (hn : 9 ≤ n) (F B : Finset (Finset (Fin n)))
    (lab : Finset (Fin n) → Fin n) (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (many : (n-1).choose ((n-1)/2) < B.card + (n-1))
    (big : (n-1).choose ((n-1)/2) < F.card) :
    ∃ V : Finset (Finset (Fin n)),
      (∀ T ∈ V, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
      F.card + V.card ≤ (n-1).choose ((n-1)/2) +
        (F.filter fun M => ∃ A ∈ V, ∃ D ∈ V, A ∩ D = M).card := by
  have hw := Nat.choose_pos (show (n-1)/2 ≤ n-1 by omega)
  have hm : 1 < F.card := by omega
  obtain ⟨e,size⟩ : ∃ e : ℕ, F.card = (n-1).choose ((n-1)/2) + e + 1 :=
    ⟨F.card - (n-1).choose ((n-1)/2) - 1, by omega⟩
  have bu := budget hn size many
  have gap : (2*(n:ℚ) + ((n/2:ℕ):ℚ)) * L F B < B.card := by
    have b : ((n-1).choose ((n-1)/2) : ℚ) + 2 ≤ B.card + (n : ℚ) := by
      exact_mod_cast (show (n-1).choose ((n-1)/2) + 2 ≤ B.card + n by omega)
    have ub : L F B ≤ limitMass n := by linarith [(Nat.cast_nonneg (α := ℚ) e)]
    have room' := (mul_le_mul_of_nonneg_left ub
      (show (0:ℚ) ≤ 2*n+ ((n/2:ℕ):ℚ) by positivity)).trans_lt (room n hn)
    linarith only [room',b]
  obtain ⟨r, hr, j, hj⟩ := large_class hn anti hm ok gap
  obtain ⟨pos, lt, lo, c1, c2, _, eq⟩ := center_facts hn hr
  have prod := (layer_bound j r pos lt _ (marked_sub ok)).1
  rw [eq] at prod
  have half := majority _ _ _ _ hw hj prod
  have cap := (class_cost hn anti hm ok hr j).trans (mul_le_mul_of_nonneg_left bu (by positivity))
  exact compress_class anti ok j r (n-1-r) _ e (by omega) c1 c2 lo size
    (affordable n r _ _ _ e hn (by omega) c1 c2 half cap)

end PrivateTags

/-!
## Six letters

The bit of index key A represents A. At each search node, s holds selected
sets and r holds available candidates. The mask d records subsets of no
selected set and p records subsets of at most one. On adding a set, p
retains its bits outside the new down-set and gains all of d. An existing
word can be marked only via p, and a future word only via d. Moving the
selected bits by any transposition must still give a mask at most s OR r
if some maximal representative can be reached from this node.

The packed tables encode down-sets and incomparable sets. The lemmas
below check the table entries and the update rules in the kernel.
-/

namespace SixTags
open Finset

abbrev Face := Finset (Fin 6)
abbrev Family := Finset Face

def marked (F : Family) : Family :=
  F.filter fun M => (M.filter fun i => ∀ N ∈ F, M.erase i ⊆ N → N = M).Nonempty

def rename (σ : Equiv.Perm (Fin 6)) (F : Family) : Family :=
  F.image fun M => M.map σ.toEmbedding

def solved (F : Family) : Prop :=
  ∃ U : Family, (∀ T ∈ U, ∀ M ∈ F, ∃ N ∈ F, M ∩ T ⊆ N ∧ N ⊆ T) ∧
    F.card + U.card ≤ 10 + (F.filter fun M => ∃ T ∈ U, ∃ V ∈ U, T ∩ V = M).card

end SixTags

namespace SixTags
def all64 : Nat := 0xffffffffffffffff
def chunk (data x : Nat) := (data >>> (x * 64)) &&& all64
def down (x : Nat) := chunk 0xffffffffffffffff5555555555555555333333333333333311111111111111110f0f0f0f0f0f0f0f05050505050505050303030303030303010101010101010100ff00ff00ff00ff005500550055005500330033003300330011001100110011000f000f000f000f0005000500050005000300030003000300010001000100010000ffff0000ffff00005555000055550000333300003333000011110000111100000f0f00000f0f000005050000050500000303000003030000010100000101000000ff000000ff0000005500000055000000330000003300000011000000110000000f0000000f00000005000000050000000300000003000000010000000100000000ffffffff000000005555555500000000333333330000000011111111000000000f0f0f0f0000000005050505000000000303030300000000010101010000000000ff00ff00000000005500550000000000330033000000000011001100000000000f000f000000000005000500000000000300030000000000010001000000000000ffff0000000000005555000000000000333300000000000011110000000000000f0f00000000000005050000000000000303000000000000010100000000000000ff000000000000005500000000000000330000000000000011000000000000000f000000000000000500000000000000030000000000000001 x
def inc (x : Nat) := chunk 0x2aaaaaaaaaaaaaaa4ccccccccccccccc0eeeeeeeeeeeeeee70f0f0f0f0f0f0f032fafafafafafafa54fcfcfcfcfcfcfc00fefefefefefefe7f00ff00ff00ff003f2affaaffaaffaa5f4cffccffccffcc0f0effeeffeeffee7770fff0fff0fff03332fffafffafffa5554fffcfffcfffc0000fffefffefffe7fff0000ffff00003fff2aaaffffaaaa5fff4cccffffcccc0fff0eeeffffeeee77ff70f0fffff0f033ff32fafffffafa55ff54fcfffffcfc00ff00fefffffefe7f7f7f00ffffff003f3f3f2affffffaa5f5f5f4cffffffcc0f0f0f0effffffee77777770fffffff033333332fffffffa55555554fffffffc00000000fffffffe7fffffff000000003fffffff2aaaaaaa5fffffff4ccccccc0fffffff0eeeeeee77ffffff70f0f0f033ffffff32fafafa55ffffff54fcfcfc00ffffff00fefefe7f7fffff7f00ff003f3fffff3f2affaa5f5fffff5f4cffcc0f0fffff0f0effee7777ffff7770fff03333ffff3332fffa5555ffff5554fffc0000ffff0000fffe7fff7fff7fff00003fff3fff3fff2aaa5fff5fff5fff4ccc0fff0fff0fff0eee77ff77ff77ff70f033ff33ff33ff32fa55ff55ff55ff54fc00ff00ff00ff00fe7f7f7f7f7f7f7f003f3f3f3f3f3f3f2a5f5f5f5f5f5f5f4c0f0f0f0f0f0f0f0e7777777777777770333333333333333255555555555555540000000000000000 x
def upStep (w : Nat) :=
  ((w &&& 0x5555555555555555) <<< 1) |||
  ((w &&& 0x3333333333333333) <<< 2) |||
  ((w &&& 0xf0f0f0f0f0f0f0f) <<< 4) |||
  ((w &&& 0xff00ff00ff00ff) <<< 8) |||
  ((w &&& 0xffff0000ffff) <<< 16) |||
  ((w &&& 0xffffffff) <<< 32)
def moved (w lo hi both k : Nat) :=
  ((w &&& lo) <<< k) ||| ((w &&& hi) >>> k) ||| (w &&& both)
def symm (s t : Nat) : Bool :=
  (Nat.ble (moved s 0x2222222222222222 0x4444444444444444 0x9999999999999999 1) t) &&
  (Nat.ble (moved s 0xa0a0a0a0a0a0a0a 0x5050505050505050 0xa5a5a5a5a5a5a5a5 3) t) &&
  (Nat.ble (moved s 0xaa00aa00aa00aa 0x5500550055005500 0xaa55aa55aa55aa55 7) t) &&
  (Nat.ble (moved s 0xaaaa0000aaaa 0x5555000055550000 0xaaaa5555aaaa5555 15) t) &&
  (Nat.ble (moved s 0xaaaaaaaa 0x5555555500000000 0xaaaaaaaa55555555 31) t) &&
  (Nat.ble (moved s 0xc0c0c0c0c0c0c0c 0x3030303030303030 0xc3c3c3c3c3c3c3c3 2) t) &&
  (Nat.ble (moved s 0xcc00cc00cc00cc 0x3300330033003300 0xcc33cc33cc33cc33 6) t) &&
  (Nat.ble (moved s 0xcccc0000cccc 0x3333000033330000 0xcccc3333cccc3333 14) t) &&
  (Nat.ble (moved s 0xcccccccc 0x3333333300000000 0xcccccccc33333333 30) t) &&
  (Nat.ble (moved s 0xf000f000f000f0 0xf000f000f000f00 0xf00ff00ff00ff00f 4) t) &&
  (Nat.ble (moved s 0xf0f00000f0f0 0xf0f00000f0f0000 0xf0f00f0ff0f00f0f 12) t) &&
  (Nat.ble (moved s 0xf0f0f0f0 0xf0f0f0f00000000 0xf0f0f0f00f0f0f0f 28) t) &&
  (Nat.ble (moved s 0xff000000ff00 0xff000000ff0000 0xff0000ffff0000ff 8) t) &&
  (Nat.ble (moved s 0xff00ff00 0xff00ff00000000 0xff00ff0000ff00ff 24) t) &&
  (Nat.ble (moved s 0xffff0000 0xffff00000000 0xffff00000000ffff 16) t)
def strip : Nat → Nat → Nat
 | 0, w => w
 | k+1, w => strip k (w &&& (w-1))

def passes (s r d p : Nat) : Bool :=
  strip 10 (s ||| r) != 0 &&
  strip 5 ((s &&& upStep p) ||| (r &&& upStep d)) != 0 &&
  symm s (s ||| r)

def wins : List Nat := [77709367272669736, 78272034066923520, 78272308940111880, 78272308940636160, 78274507666096128, 78274645165342728, 78274645165867008, 78274645366669320, 78274679726407680, 1452455135207768192, 1459773759478579200, 1612359069703088256, 1612359070239950976, 1612394254075168896, 1614655366451167232]

def dfs : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, s,r,d,p => !passes s r d p || wins.contains s
  | k+1, s,r,d,p =>
    let b := 1 <<< k
    if r &&& b == 0 then dfs k s r d p else
    !passes s r d p ||
     (dfs k s (r ^^^ b) d p &&
      dfs k (s ||| b) (r &&& inc k) (d &&& (all64 ^^^ down k))
        ((p &&& (all64 ^^^ down k)) ||| d))

end SixTags

namespace SixTags
open Finset

private theorem rename_mem (σ : Equiv.Perm (Fin 6)) {F : Family} {M : Face}
    (h : M ∈ F) : M.map σ.toEmbedding ∈ rename σ F :=
  mem_image.mpr ⟨M, h, rfl⟩

private theorem rename_card (σ : Equiv.Perm (Fin 6)) (F : Family) :
    (rename σ F).card = F.card :=
  card_image_of_injective _ (map_injective σ.toEmbedding)

private theorem rename_trans (σ τ : Equiv.Perm (Fin 6)) (F : Family) :
    rename τ (rename σ F) = rename (σ.trans τ) F := by
  simp only [rename, image_image, Function.comp_def, map_map]
  rfl

private theorem rename_anti (σ : Equiv.Perm (Fin 6)) {F : Family}
    (ha : IsAntichain (· ⊆ ·) (F : Set Face)) :
    IsAntichain (· ⊆ ·) (rename σ F : Set Face) := by
  intro A hA B hB hne hs
  obtain ⟨M, hM, rfl⟩ := mem_image.mp hA
  obtain ⟨N, hN, rfl⟩ := mem_image.mp hB
  exact hne (congrArg (map σ.toEmbedding) (ha.eq hM hN (map_subset_map.mp hs)))

/-- The witness for a private deletion is transported by the permutation. -/
private theorem rename_marked (σ : Equiv.Perm (Fin 6)) (F : Family) :
    (marked F).card ≤ (marked (rename σ F)).card := by
  refine card_le_card_of_injOn (map σ.toEmbedding) ?_ (map_injective _).injOn
  intro M hM
  obtain ⟨hm, i, hi⟩ := mem_filter.mp hM
  obtain ⟨him, unique⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨rename_mem σ hm, σ.toEmbedding i, mem_filter.mpr
    ⟨mem_map.mpr ⟨i, him, rfl⟩, ?_⟩⟩
  intro N hN sub
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hN
  rw [← map_erase] at sub
  exact congrArg (map σ.toEmbedding) (unique A hA (map_subset_map.mp sub))

/-- Transport the list of tags and each pair witnessing a recovered word. -/
theorem rename_solved (σ : Equiv.Perm (Fin 6)) {F : Family} (h : solved F) :
    solved (rename σ F) := by
  obtain ⟨U, htag, hcnt⟩ := h
  refine ⟨rename σ U, ?_, ?_⟩
  · intro T ht M hm
    obtain ⟨A, hA, rfl⟩ := mem_image.mp ht
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hm
    obtain ⟨N, hN, hn, hs⟩ := htag A hA B hB
    refine ⟨N.map σ.toEmbedding, rename_mem σ hN, ?_, map_subset_map.mpr hs⟩
    rw [← map_inter]
    exact map_subset_map.mpr hn
  · rw [rename_card, rename_card]
    refine hcnt.trans (Nat.add_le_add_left ?_ 10)
    refine card_le_card_of_injOn (map σ.toEmbedding) ?_ (map_injective _).injOn
    intro M hM
    obtain ⟨hm, T, ht, V, hv, he⟩ := mem_filter.mp hM
    refine mem_filter.mpr ⟨rename_mem σ hm, T.map σ.toEmbedding, rename_mem σ ht,
      V.map σ.toEmbedding, rename_mem σ hv, ?_⟩
    rw [← map_inter, he]

/-- It suffices to check a highest-scoring member of each permutation orbit. -/
theorem via_max (score : Family → ℕ)
    (core : ∀ F : Family, IsAntichain (· ⊆ ·) (F : Set Face) → 10 < F.card →
      6 ≤ (marked F).card → (∀ σ, score (rename σ F) ≤ score F) → solved F)
    (F : Family) (ha : IsAntichain (· ⊆ ·) (F : Set Face))
    (hf : 10 < F.card) (hb : 6 ≤ (marked F).card) : solved F := by
  obtain ⟨σ, _, hmax⟩ := exists_max_image (univ : Finset (Equiv.Perm (Fin 6)))
    (fun σ => score (rename σ F)) univ_nonempty
  have hs : solved (rename σ F) := by
    refine core _ (rename_anti σ ha) (by rwa [rename_card]) (hb.trans (rename_marked σ F)) ?_
    intro τ
    rw [rename_trans]
    exact hmax _ (mem_univ _)
  have he := rename_solved σ.symm hs
  rw [rename_trans, Equiv.self_trans_symm] at he
  change solved (F.image (fun M => M.map (Function.Embedding.refl (Fin 6)))) at he
  simpa only [map_refl, image_id'] using he

end SixTags

namespace SixTags

/-- The remaining families after the six-letter search, with the original
letters indexed from zero. Each has eleven members. -/
def finals : List Family :=
  [ {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2, 5}, {1, 3, 5}, {2, 3, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1, 4}, {0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {2, 3, 4}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1}, {0, 2, 4}, {0, 3, 4}, {2, 3, 4}, {1, 2, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {2, 3, 4}, {1, 2, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1, 4}, {0, 2, 4}, {1, 2, 4}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1}, {1, 3, 4}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1, 4}, {1, 3, 4}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1}, {2, 3, 4}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{2, 3, 4}, {0, 1, 5}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}},
    {{0, 1, 2}, {1, 2, 3}, {1, 2, 4}, {0, 3, 4}, {1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {0, 1, 4, 5}, {0, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}},
    {{1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {0, 4, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}},
    {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {0, 1, 5}, {1, 2, 3, 5}, {0, 2, 4, 5}, {1, 2, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}},
    {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3, 4}, {0, 1, 5}, {1, 2, 3, 5}, {0, 2, 4, 5}, {1, 2, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}},
    {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}, {0, 2, 4, 5}, {1, 2, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}},
    {{1, 2, 3, 4}, {0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}, {0, 1, 4, 5}, {0, 2, 4, 5}, {1, 2, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}} ]

/- Explicit witnesses for each family. Kernel reduction checks both the
covering property and the number of pairwise intersections recovered. -/
set_option maxHeartbeats 1000000 in
theorem finals_ok : ∀ F ∈ finals, solved F := by
  intro F hF
  simp only [finals, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨{{1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 4}, {0, 2, 3, 4}, {0, 1, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 2, 3, 4}, {1, 2, 3, 5}, {0, 1, 2, 4, 5}, {2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 2, 3, 4}, {1, 2, 3, 5}, {0, 1, 2, 4, 5}, {2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {0, 1, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 2, 3, 5}, {1, 2, 3, 5}, {0, 2, 4, 5}, {0, 1, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5}}, ?_⟩
    decide +kernel
  · refine ⟨{{0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5}}, ?_⟩
    decide +kernel

end SixTags

namespace SixTags
open Finset

/-- Subtracting one preserves every bit above a set bit. -/
private theorem preserve_above {w i j : ℕ} (hi : w.testBit i) (hij : i < j) :
    (w - 1).testBit j = w.testBit j := by
  have hn : w % (2^j) ≠ 0 := by
    intro he
    have h := Nat.testBit_mod_two_pow w j i
    simp only [he, Nat.zero_testBit, hij, decide_true, hi, Bool.and_self, Bool.false_eq_true] at h
  have hd : (w-1) / (2^j) = w / (2^j) := by
    have h := Nat.div_add_mod w (2^j)
    have hlt := Nat.mod_lt w (show 0 < 2^j by positivity)
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (w / 2^j)]
      omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hd]

/-- At most one represented bit disappears in a single step of strip. -/
theorem strip_nonzero {α : Type*} (idx : α → ℕ) (hinj : Function.Injective idx)
    (S : Finset α) (w k : ℕ) (hits : ∀ a ∈ S, w.testBit (idx a)) (sz : k < S.card) :
    strip k w ≠ 0 := by
  classical
  induction k generalizing S w with
  | zero =>
      obtain ⟨a, ha⟩ := card_pos.mp sz
      have h := hits a ha
      rw [strip]
      intro he
      simp only [he, Nat.zero_testBit, Bool.false_eq_true] at h
  | succ k ih =>
      obtain ⟨a, ha, hmin⟩ := S.exists_min_image idx (card_pos.mp (by omega))
      rw [strip]
      refine ih (S.erase a) _ ?_ ?_
      · intro b hb
        obtain ⟨hne, hmem⟩ := mem_erase.mp hb
        have hlt := lt_of_le_of_ne (hmin b hmem) (fun h => hne (hinj h.symm))
        rw [Nat.testBit_and, preserve_above (hits a ha) hlt, hits b hmem]
        rfl
      · rw [card_erase_of_mem ha]
        omega

end SixTags

namespace SixTags
open Finset

/-- Both words and families are represented by bit sets. -/
def pack {α : Type*} (idx : α → ℕ) (s : Finset α) :=
  s.fold (fun x y : ℕ => x ||| y) 0 (fun a => (2 : ℕ) ^ idx a)

def key (A : Face) := pack Fin.val A
def score (F : Family) := pack key F

private theorem pack_spec {α : Type*} (idx : α → ℕ) (s : Finset α) (i : ℕ) :
    (pack idx s).testBit i ↔ ∃ a ∈ s, idx a = i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [pack, fold_empty, Nat.zero_testBit, Bool.false_eq_true, notMem_empty,
      false_and, exists_false]
  | @insert a s ha ih =>
    rw [pack,fold_insert ha,Nat.testBit_or,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    change idx a = i ∨ (pack idx s).testBit i ↔ _
    rw [ih]
    simp only [mem_insert, exists_eq_or_imp]

private theorem key_spec (A : Face) (i : Fin 6) : (key A).testBit i.val ↔ i ∈ A := by
  rw [key,pack_spec]
  exact ⟨fun ⟨x,hx,e⟩ => Fin.ext e ▸ hx,fun hi => ⟨i,hi,rfl⟩⟩

private theorem key_lt (A : Face) : key A < 64 := by
  change key A < 2 ^ 6
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro e
  rw [key,pack_spec] at e
  obtain ⟨x,_,rfl⟩ := e
  omega

private theorem key_inj : Function.Injective key := by
  intro A B eq
  ext i
  rw [← key_spec,← key_spec,eq]

private theorem score_spec (F : Family) (M : Face) : (score F).testBit (key M) ↔ M ∈ F := by
  rw [score,pack_spec]
  exact ⟨fun ⟨N,hN,e⟩ => key_inj e ▸ hN,fun h => ⟨M,h,rfl⟩⟩

private theorem score_inj : Function.Injective score := by
  intro F G eq
  ext M
  rw [← score_spec,← score_spec,eq]

private theorem all_spec (A : Face) : all64.testBit (key A) := by
  change Nat.testBit (2^64-1) (key A)
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (key_lt A)

private theorem subset_of_bits {A B : Face} (e : key A &&& key B = key A) : A ⊆ B := by
  intro i hi
  have h := (key_spec A i).mpr hi
  apply (key_spec B i).mp
  have t := congrArg (fun x : ℕ => x.testBit i.val) e
  simpa only [Nat.testBit_and, h, Bool.true_and] using t

set_option maxHeartbeats 1500000 in
private theorem tables : ∀ i j : Fin 64,
    (i.val &&& j.val ≠ i.val → (down j.val).testBit i.val = false) ∧
    (i.val &&& j.val ≠ i.val → j.val &&& i.val ≠ j.val → (inc j.val).testBit i.val) := by
  decide +kernel

private theorem keep_down {A B : Face} (h : ¬ A ⊆ B) :
    (all64 ^^^ down (key B)).testBit (key A) := by
  have hb := (tables ⟨_,key_lt A⟩ ⟨_,key_lt B⟩).1 (fun e => h (subset_of_bits e))
  rw [Nat.testBit_xor,all_spec,hb]
  rfl

private theorem keep_inc {A B : Face} (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A) :
    (inc (key B)).testBit (key A) :=
  (tables ⟨_,key_lt A⟩ ⟨_,key_lt B⟩).2
    (fun e => ab (subset_of_bits e)) (fun e => ba (subset_of_bits e))

private theorem key_erase {A : Face} {i : Fin 6} (hi : i ∈ A) :
    key (A.erase i) = key A ^^^ 2^i.val := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases hn : n < 6
  · let j : Fin 6 := ⟨n,hn⟩
    change (key (A.erase i)).testBit j.val = ((key A).testBit j.val ^^ decide (i.val = j.val))
    by_cases h : i = j
    · subst i
      apply Bool.eq_iff_iff.mpr; simp only [key_spec, mem_erase, ne_eq, not_true_eq_false, hi, and_true,
          decide_true, Bool.bne_true, Bool.not_eq_eq_eq_not, Bool.not_true, false_iff, Bool.not_eq_false]
    have hn' : i.val ≠ j.val := fun e => h (Fin.ext e)
    apply Bool.eq_iff_iff.mpr; simp only [key_spec, mem_erase, ne_eq, Ne.symm h, not_false_eq_true, true_and,
        hn', decide_false, Bool.bne_false]
  have low : 64 ≤ 2^n := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ n))
  rw [Nat.testBit_lt_two_pow ((key_lt _).trans_le low),
      Nat.testBit_lt_two_pow ((key_lt _).trans_le low)]
  simp only [show i.val ≠ n by omega, decide_false, bne_self_eq_false]

private theorem up_table : ∀ i : Fin 6, ∀ n : Fin 64,
    n.val.testBit i.val → (upStep (2^(n.val ^^^ 2^i.val))).testBit n.val := by
  decide +kernel

private theorem up_hit {A : Face} {i : Fin 6} {w : ℕ}
    (hi : i ∈ A) (hit : w.testBit (key (A.erase i))) : (upStep w).testBit (key A) := by
  rw [key_erase hi] at hit
  have h := up_table i ⟨_,key_lt A⟩ ((key_spec A i).mpr hi)
  have imp (j : ℕ) (hj : Nat.testBit (2^(key A ^^^ 2^i.val)) j) : w.testBit j := by
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    exact hj ▸ hit
  simp only [upStep,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  rcases h with h | h <;> first | exact .inr ⟨h.1,imp _ h.2.1,h.2.2⟩ | skip
  rcases h with h | h <;> first | exact .inl (.inr ⟨h.1,imp _ h.2.1,h.2.2⟩) | skip
  rcases h with h | h <;> first | exact .inl (.inl (.inr ⟨h.1,imp _ h.2.1,h.2.2⟩)) | skip
  rcases h with h | h <;> first | exact .inl (.inl (.inl (.inr ⟨h.1,imp _ h.2.1,h.2.2⟩))) | skip
  rcases h with h | h
  · exact .inl (.inl (.inl (.inl (.inl ⟨h.1,imp _ h.2.1,h.2.2⟩))))
  · exact .inl (.inl (.inl (.inl (.inr ⟨h.1,imp _ h.2.1,h.2.2⟩))))

set_option maxHeartbeats 1000000 in
private theorem wins_eq : wins = finals.map score := by decide +kernel


def Low (F : Family) (s : ℕ) := ∀ n, s.testBit n → ∃ A ∈ F, key A = n
def High (F : Family) (t : ℕ) := ∀ A ∈ F, t.testBit (key A)

theorem high_score {F : Family} {t : ℕ} (high : High F t) : score F ≤ t := by
  apply Nat.le_of_testBit
  intro n hn
  obtain ⟨A,ha,rfl⟩ := (pack_spec _ _ _).mp hn
  exact high A ha

end SixTags

namespace SixTags
open Finset

private abbrev Fits (i j : Fin 6) (x y : ℕ) :=
  y < 64 ∧ ∀ z : Fin 6, y.testBit z.val = x.testBit (Equiv.swap i j z).val

private abbrev ShiftSpec (i j : Fin 6) (lo hi both k : ℕ) :=
  ∀ n : Fin 64,
    (lo.testBit n.val → Fits i j n.val (n.val + k)) ∧
    (hi.testBit n.val → Fits i j n.val (n.val - k)) ∧
    (both.testBit n.val → Fits i j n.val n.val)

private theorem fits_key {i j : Fin 6} {A : Face} {y : ℕ} (e : Fits i j (key A) y) :
    key (A.map (Equiv.swap i j).toEmbedding) = y := by
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 6
  · let z : Fin 6 := ⟨n, hn⟩
    change (key _).testBit z.val = y.testBit z.val
    rw [e.2 z]
    apply Bool.eq_iff_iff.mpr
    rw [key_spec, key_spec, mem_map_equiv, Equiv.symm_swap]
  have low : 64 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ n)
  rw [Nat.testBit_lt_two_pow ((key_lt _).trans_le low), Nat.testBit_lt_two_pow (e.1.trans_le low)]

private theorem check_move {F : Family} {s t : ℕ} (low : Low F s) (high : High F t)
    (best : ∀ σ, score (rename σ F) ≤ score F) (i j : Fin 6) {lo hi both k : ℕ}
    (spec : ShiftSpec i j lo hi both k) : Nat.ble (moved s lo hi both k) t := by
  rw [Nat.ble_eq]
  refine le_trans ?_ ((best (Equiv.swap i j)).trans (high_score high))
  apply Nat.le_of_testBit
  intro n hn
  have found {A : Face} (ha : A ∈ F) (eq : Fits i j (key A) n) :
      (score (rename (Equiv.swap i j) F)).testBit n := by
    rw [← fits_key eq, score_spec]
    exact mem_image.mpr ⟨A, ha, rfl⟩
  simp only [moved, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn
  rcases hn with (⟨ge, hs, bit⟩ | ⟨hs, bit⟩) | ⟨hs, bit⟩
  · obtain ⟨A, ha, e⟩ := low _ hs
    rw [← e] at bit
    apply found ha
    have hh : Fits i j (key A) (key A + k) := (spec ⟨_,key_lt A⟩).1 bit
    rwa [show key A + k = n by omega] at hh
  · obtain ⟨A, ha, e⟩ := low _ hs
    rw [← e] at bit
    apply found ha
    have hh : Fits i j (key A) (key A - k) := (spec ⟨_,key_lt A⟩).2.1 bit
    rwa [show key A - k = n by omega] at hh
  · obtain ⟨A, ha, rfl⟩ := low _ hs
    exact found ha ((spec ⟨_,key_lt A⟩).2.2 bit)

set_option maxHeartbeats 1500000 in
theorem symmetry {F : Family} {s t : ℕ} (low : Low F s) (high : High F t)
    (best : ∀ σ, score (rename σ F) ≤ score F) : symm s t := by
  simp only [symm, Bool.and_eq_true]
  repeat' apply And.intro
  · exact check_move low high best 0 1 (by decide +kernel)
  · exact check_move low high best 0 2 (by decide +kernel)
  · exact check_move low high best 0 3 (by decide +kernel)
  · exact check_move low high best 0 4 (by decide +kernel)
  · exact check_move low high best 0 5 (by decide +kernel)
  · exact check_move low high best 1 2 (by decide +kernel)
  · exact check_move low high best 1 3 (by decide +kernel)
  · exact check_move low high best 1 4 (by decide +kernel)
  · exact check_move low high best 1 5 (by decide +kernel)
  · exact check_move low high best 2 3 (by decide +kernel)
  · exact check_move low high best 2 4 (by decide +kernel)
  · exact check_move low high best 2 5 (by decide +kernel)
  · exact check_move low high best 3 4 (by decide +kernel)
  · exact check_move low high best 3 5 (by decide +kernel)
  · exact check_move low high best 4 5 (by decide +kernel)

end SixTags

namespace SixTags

/-- At a candidate bit, accepted subtrees for inclusion and exclusion
suffice even if the current node itself fails an early test. -/
private theorem certify_fork (k s r d p : Nat) (hr : (r &&& (1 <<< k) == 0) = false)
    (left : dfs k s (r ^^^ (1 <<< k)) d p = true)
    (right : dfs k (s ||| (1 <<< k)) (r &&& inc k) (d &&& (all64 ^^^ down k))
      ((p &&& (all64 ^^^ down k)) ||| d) = true) :
    dfs (k+1) s r d p = true := by
  simp only [dfs, hr, Bool.false_eq_true, if_false, left, right, Bool.and_self, Bool.or_true]

private theorem certify_skip (k s r d p : Nat) (hr : (r &&& (1 <<< k) == 0) = true)
    (next : dfs k s r d p = true) : dfs (k+1) s r d p = true := by
  rw [dfs]
  simp only [hr, if_true, next]

section

/- Each block starts from an explicit state to limit memory use during
kernel reduction. The equations above check that these states belong to
the search starting at the empty family. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_1 :
    dfs 56 0 0xffffffffffffff all64 all64 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_2 :
    dfs 52 0x100000000000000 0xefefefefefefe 0xfefefefefefefefe all64 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_3 :
    dfs 44 0x110000000000000 0xeeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_4 :
    dfs 44 0x110100000000000 0xeeefeeeeeee 0xfeeeeeeefeeeeeee 0xfffefeeefffefeee = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_5 :
    dfs 44 0x114000000000000 0xeeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_6 :
    dfs 42 0x114100000000000 0x2eafeeaeeea 0xfeeaeeeafeeaeeea 0xfffefeeefffefeee = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_7 :
    dfs 42 0x114140000000000 0x2eafeeaeaea 0xfeeaeaeafeeaeaea 0xfffefeeafffefeea = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_8 :
    dfs 49 0x116000000000000 0xfee8fee8fee8 0xfee8fee8fee8fee8 0xfffefffefffefffe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_9 :
    dfs 51 0x1000000000000000 0x6eeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_10 :
    dfs 51 0x1008000000000000 0xeee0eee0eee0 0xeee0eee0eee0eee0 0xfffefffefffefffe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_11 :
    dfs 57 0x1400000000000000 0xeaeaeaeaeaeaea 0xeaeaeaeaeaeaeaea 0xfefefefefefefefe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_12 :
    dfs 57 0x1600000000000000 0xe8e8e8e8e8e8e8 0xe8e8e8e8e8e8e8e8 0xfefefefefefefefe = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
private theorem checked_13 :
    dfs 62 0x4000000000000000 0x2aaaaaaaaaaaaaaa 0xaaaaaaaaaaaaaaaa all64 = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4800 in
/-- Complete six-letter search from an unrestricted initial state. -/
theorem certified : dfs 64 0 all64 all64 all64 = true :=
  certify_fork 63 0 all64 all64 all64 (by decide +kernel)
    (certify_fork 62 0 0x7fffffffffffffff all64 all64 (by decide +kernel)
      (certify_fork 61 0 0x3fffffffffffffff all64 all64 (by decide +kernel)
        (certify_fork 60 0 0x1fffffffffffffff all64 all64 (by decide +kernel)
          (certify_fork 59 0 0xfffffffffffffff all64 all64 (by decide +kernel)
            (certify_fork 58 0 0x7ffffffffffffff all64 all64 (by decide +kernel)
              (certify_fork 57 0 0x3ffffffffffffff all64 all64 (by decide +kernel)
                (certify_fork 56 0 0x1ffffffffffffff all64 all64 (by decide +kernel)
                  checked_1
                  (certify_fork 55 0x100000000000000 0xfefefefefefefe 0xfefefefefefefefe all64 (by decide +kernel)
                    (certify_fork 54 0x100000000000000 0x7efefefefefefe 0xfefefefefefefefe all64 (by decide +kernel)
                      (certify_fork 53 0x100000000000000 0x3efefefefefefe 0xfefefefefefefefe all64 (by decide +kernel)
                        (certify_fork 52 0x100000000000000 0x1efefefefefefe 0xfefefefefefefefe all64 (by decide +kernel)
                          checked_2
                          (certify_fork 51 0x110000000000000 0xefeeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                            (certify_fork 50 0x110000000000000 0x6feeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                              (certify_fork 49 0x110000000000000 0x2feeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                (certify_skip 48 0x110000000000000 0xfeeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                  (certify_fork 47 0x110000000000000 0xfeeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                    (certify_fork 46 0x110000000000000 0x7eeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                      (certify_fork 45 0x110000000000000 0x3eeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                        (certify_fork 44 0x110000000000000 0x1eeefeeefeee 0xfeeefeeefeeefeee 0xfffefffefffefffe (by decide +kernel)
                                          checked_3
                                          checked_4)
                                        (by decide +kernel))
                                      (by decide +kernel))
                                    (by decide +kernel)))
                                (by decide +kernel))
                              (certify_fork 49 0x114000000000000 0x2feeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                (certify_skip 48 0x114000000000000 0xfeeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                  (certify_fork 47 0x114000000000000 0xfeeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                    (certify_fork 46 0x114000000000000 0x7eeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                      (certify_fork 45 0x114000000000000 0x3eeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                        (certify_fork 44 0x114000000000000 0x1eeafeeafeea 0xfeeafeeafeeafeea 0xfffefffefffefffe (by decide +kernel)
                                          checked_5
                                          (certify_fork 43 0x114100000000000 0xeeafeeaeeea 0xfeeaeeeafeeaeeea 0xfffefeeefffefeee (by decide +kernel)
                                            (certify_fork 42 0x114100000000000 0x6eafeeaeeea 0xfeeaeeeafeeaeeea 0xfffefeeefffefeee (by decide +kernel)
                                              checked_6
                                              checked_7)
                                            (by decide +kernel)))
                                        (by decide +kernel))
                                      (by decide +kernel))
                                    (by decide +kernel)))
                                checked_8))
                            (by decide +kernel)))
                        (by decide +kernel))
                      (by decide +kernel))
                    (by decide +kernel)))
                (by decide +kernel))
              (by decide +kernel))
            (by decide +kernel))
          (certify_fork 59 0x1000000000000000 0xeeeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
            (certify_fork 58 0x1000000000000000 0x6eeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
              (certify_fork 57 0x1000000000000000 0x2eeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                (certify_skip 56 0x1000000000000000 0xeeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                  (certify_fork 55 0x1000000000000000 0xeeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                    (certify_fork 54 0x1000000000000000 0x6eeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                      (certify_fork 53 0x1000000000000000 0x2eeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                        (certify_skip 52 0x1000000000000000 0xeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                          (certify_fork 51 0x1000000000000000 0xeeeeeeeeeeeee 0xeeeeeeeeeeeeeeee all64 (by decide +kernel)
                            checked_9
                            checked_10))
                        (by decide +kernel))
                      (by decide +kernel))
                    (by decide +kernel)))
                (by decide +kernel))
              (certify_fork 57 0x1400000000000000 0x2eaeaeaeaeaeaea 0xeaeaeaeaeaeaeaea 0xfefefefefefefefe (by decide +kernel)
                checked_11
                checked_12))
            (by decide +kernel)))
        (by decide +kernel))
      checked_13)
    (by decide +kernel)
end
end SixTags

namespace SixTags
open Finset

/-- At stage k the chosen words s belong to F. Every other member
must be in the remaining mask r at an index below k. A private deletion
of a chosen member is still allowed by p (at most one covering word
seen so far). A private deletion of any other member is allowed by d
(no covering word seen so far). -/
private structure State (F : Family) (k s r d p : ℕ) : Prop where
  low : Low F s
  rest : ∀ M ∈ F, ¬ s.testBit (key M) → r.testBit (key M) ∧ key M < k
  privateHit : ∀ M ∈ F, ∀ i ∈ M, (∀ N ∈ F, M.erase i ⊆ N → N = M) →
    (if s.testBit (key M) then p else d).testBit (key (M.erase i))

variable {F : Family} {k s r d p : ℕ}

private theorem initial (F : Family) : State F 64 0 all64 all64 all64 := by
  constructor
  · intro n hn
    simp only [Nat.zero_testBit, Bool.false_eq_true] at hn
  · exact fun M _ _ => ⟨all_spec M,key_lt M⟩
  · intro M _ i _ _
    rw [ite_self]
    exact all_spec _

private theorem State.high (h : State F k s r d p) : High F (s ||| r) := by
  intro M hm
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases sel : s.testBit (key M)
  · exact .inl sel
  exact .inr (h.rest M hm sel).1

private theorem State.markedHit (h : State F k s r d p) :
    High (marked F) ((s &&& upStep p) ||| (r &&& upStep d)) := by
  intro M hm
  obtain ⟨hM,i,hi⟩ := mem_filter.mp hm
  obtain ⟨him,unique⟩ := mem_filter.mp hi
  have hit := h.privateHit M hM i him unique
  simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  by_cases sel : s.testBit (key M)
  · rw [if_pos sel] at hit
    exact .inl ⟨sel,up_hit him hit⟩
  rw [if_neg sel] at hit
  exact .inr ⟨(h.rest M hM sel).1,up_hit him hit⟩

private theorem State.exclusion (h : State F (k+1) s r d p)
    (out : ∀ M ∈ F, ¬ s.testBit (key M) → key M ≠ k) (t : ℕ)
    (pres : ∀ i < k, r.testBit i → t.testBit i) : State F k s t d p := by
  refine ⟨h.low,?_,h.privateHit⟩
  intro M hm sel
  obtain ⟨hr,hi⟩ := h.rest M hm sel
  have ne := out M hm sel
  exact ⟨pres _ (by omega) hr,by omega⟩

private theorem State.inclusion (h : State F (k+1) s r d p)
    (ha : IsAntichain (· ⊆ ·) (F : Set Face))
    {A : Face} (hA : A ∈ F) (e : key A = k) (fresh : ¬ s.testBit (key A)) :
    State F k (s ||| (1 <<< k)) (r &&& inc k) (d &&& (all64 ^^^ down k))
      ((p &&& (all64 ^^^ down k)) ||| d) := by
  subst k
  have bit (j : ℕ) : (s ||| (1 <<< key A)).testBit j ↔ s.testBit j ∨ key A = j := by
    rw [Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq]
  constructor
  · intro j hj
    rcases (bit j).mp hj with hs|eq
    · exact h.low j hs
    exact ⟨A,hA,eq⟩
  · intro M hm sel
    obtain ⟨ns,ne⟩ := not_or.mp (mt (bit _).mpr sel)
    have diff : A ≠ M := fun eq => ne (congrArg key eq)
    obtain ⟨hr,lt⟩ := h.rest M hm ns
    have ok := keep_inc (A:=M) (B:=A)
      (fun a => diff (ha.eq hm hA a).symm) (fun a => diff (ha.eq hA hm a))
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨hr,ok⟩,by omega⟩
  intro M hm i hi unique
  have old := h.privateHit M hm i hi unique
  by_cases eq : A = M
  · subst M
    rw [if_neg fresh] at old
    rw [if_pos ((bit _).mpr (.inr rfl)),Nat.testBit_or,Bool.or_eq_true]
    exact .inr old
  have keep := keep_down (A:=M.erase i) (B:=A) fun sub => eq (unique A hA sub)
  have ne : key A ≠ key M := fun ek => eq (key_inj ek)
  by_cases hs : s.testBit (key M)
  · rw [if_pos hs] at old
    rw [if_pos ((bit _).mpr (.inl hs)),Nat.testBit_or,Bool.or_eq_true]
    exact .inl (by rw [Nat.testBit_and,Bool.and_eq_true]; exact ⟨old,keep⟩)
  rw [if_neg hs] at old
  have neg := mt (bit (key M)).mp (not_or.mpr ⟨hs,ne⟩)
  rw [if_neg neg,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨old,keep⟩

private theorem State.finished (h : State F 0 s r d p) : score F = s := by
  apply Nat.le_antisymm
  · apply high_score
    intro M hm
    by_contra miss
    exact (Nat.not_lt_zero _) (h.rest M hm miss).2
  apply Nat.le_of_testBit
  intro i hi
  obtain ⟨M,hm,rfl⟩ := h.low i hi
  exact (score_spec _ _).mpr hm

private theorem State.passes_ok (h : State F k s r d p) (hf : 10 < F.card)
    (hb : 6 ≤ (marked F).card) (best : ∀ σ, score (rename σ F) ≤ score F) :
    passes s r d p := by
  have many := strip_nonzero key key_inj F _ 10 h.high hf
  have enough := strip_nonzero key key_inj (marked F) _ 5 h.markedHit hb
  simp only [passes,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨many,enough⟩,symmetry h.low h.high best⟩

private theorem search_sound (ha : IsAntichain (· ⊆ ·) (F : Set Face))
    (hf : 10 < F.card) (hb : 6 ≤ (marked F).card)
    (best : ∀ σ, score (rename σ F) ≤ score F)
    (h : State F k s r d p) (ok : dfs k s r d p) : score F ∈ wins := by
  induction k generalizing s r d p with
  | zero =>
    rw [h.finished]
    simpa only [dfs,h.passes_ok hf hb best,Bool.not_true,Bool.false_or,
      List.contains_iff_mem] using ok
  | succ k ih =>
    rw [dfs] at ok
    split at ok
    · rename_i gone
      refine ih (h.exclusion ?_ r (fun _ _ hp => hp)) ok
      intro M hm sel eq
      have hit := (h.rest M hm sel).1
      rw [eq] at hit
      have z := beq_iff_eq.mp gone
      have bad := congrArg (fun w : ℕ => w.testBit k) z
      simp only [Nat.one_shiftLeft, Nat.testBit_and, hit, Nat.testBit_two_pow_self,
          Bool.and_self, Nat.zero_testBit, Bool.true_eq_false] at bad
    simp only [h.passes_ok hf hb best,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
    by_cases pick : ∃ A ∈ F, ¬ s.testBit (key A) ∧ key A = k
    · obtain ⟨A,hA,fresh,e⟩ := pick
      exact ih (h.inclusion ha hA e fresh) ok.2
    refine ih (h.exclusion (fun M hm hs e => pick ⟨M,hm,hs,e⟩) _ ?_) ok.1
    intro i hi hit
    simp only [Nat.one_shiftLeft, Nat.testBit_xor, hit, ne_eq, Ne.symm (ne_of_lt hi),
        not_false_eq_true, Nat.testBit_two_pow_of_ne, Bool.bne_false]

theorem six (F : Family) (ha : IsAntichain (· ⊆ ·) (F : Set Face))
    (hf : 10 < F.card) (hb : 6 ≤ (marked F).card) : solved F := by
  refine via_max score ?_ F ha hf hb
  intro G ag fg bg best
  have listed := search_sound ag fg bg best (initial G) certified
  rw [wins_eq] at listed
  obtain ⟨K,hK,eq⟩ := List.mem_map.mp listed
  exact score_inj eq ▸ finals_ok K hK

end SixTags

open Finset in
theorem selectTags : OtherSizes.H2 := by
  intro m hm h6 h7 F priv B w anti big _ more _
  by_cases eq : m = 5
  · subst m
    apply SixTags.six F anti big
    change 10 < (SixTags.marked F).card + 5 at more
    omega
  have pickM (M : Finset (Fin (m+1))) : ∃ i : Fin (m+1), M ∈ B → i ∈ priv M := by
    by_cases h : M ∈ B
    · obtain ⟨i,hi⟩ := (mem_filter.mp h).2
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  let lab M := Classical.choose (pickM M)
  have ok : PrivateTags.labelsOk F B lab :=
    ⟨filter_subset _ _,fun M hM => mem_filter.mp (Classical.choose_spec (pickM M) hM)⟩
  exact PrivateTags.large_case (n := m+1) (by omega) F B lab anti ok more big

end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425018
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424879
-- The same decomposition works down to seven letters. We used the
-- weaker lower bound on n in pay_free above for this reason.
section
namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

def nc (B : Finset (Finset (Fin n))) :=
  (B.filter fun M => M.card - 1 ∉ I n).card

def oddCost (F B : Finset (Finset (Fin n))) :=
  ((F \ B).filter fun M => M.card ≠ 4).card

def bill (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n) (r : ℕ) :=
  ∑ T ∈ (freeFaces F B lab).filter (fun T => T.card = r), (exits F T).card

def totalBill (F B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n) :=
  ∑ r ∈ I n, bill F B lab r

theorem tally (ok : labelsOk F B lab) :
    (∑ r ∈ I n, ∑ j : Fin n, (marked B lab j r).card) + nc B = B.card := by
  have h := marked_count ok
  have eq : (∑ r ∈ I n, ∑ j : Fin n, (marked B lab j r).card) =
      (B.filter fun M => M.card - 1 ∈ I n).card := by exact_mod_cast h
  rw [eq]
  exact card_filter_add_card_filter_not _

theorem bill_bound (hn : 7 ≤ n) (F B : Finset (Finset (Fin n)))
    (lab : Finset (Fin n) → Fin n) :
    (totalBill F B lab : ℚ) ≤ n * ∑ T ∈ freeFaces F B lab, charge F T := by
  have h := pay_free hn F B lab
  rw [← sum_div] at h
  unfold totalBill bill
  rw [Nat.cast_sum, mul_comm]
  exact (div_le_iff₀ (by positivity : (0 : ℚ) < n)).mp h

set_option maxHeartbeats 800000 in
lemma min_nonmark (hn : n = 7 ∨ n = 8) (a : ℕ) (ha : a < n) :
    (if n = 7 then (4 : ℚ) else 4 + (if a = 4 then 0 else 1)) ≤
      (n : ℚ) * (((n-1).choose ((n-1)/2) : ℚ) * (1 / (n.choose a : ℚ))) := by
  rcases hn with rfl|rfl <;> interval_cases a <;> norm_num [Nat.choose]

set_option maxHeartbeats 800000 in
lemma min_mark (hn : n = 7 ∨ n = 8) (a : ℕ) (ha : a < n) :
    (n : ℚ) + (if a ∉ I n then if n = 7 then (7 : ℚ)/3 else 16/3 else 0) ≤
      (n : ℚ) * (((n-1).choose ((n-1)/2) : ℚ) * (1 / ((n-1).choose a : ℚ))) := by
  rcases hn with rfl|rfl <;> interval_cases a <;> norm_num [I, Nat.choose]

set_option maxHeartbeats 800000 in
theorem small_budget (hn : n = 7 ∨ n = 8)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    3 * totalBill F B lab + (if n = 7 then 7 else 16) * nc B +
      3 * (if n = 7 then 0 else oddCost F B) +
      12 * (F.card - B.card) + 3 * n * B.card ≤ 3 * n * (n-1).choose ((n-1)/2) := by
  have hp := no_full ha hm
  have cf (M : Finset (Fin n)) (hM : M ∈ F) : M.card < n := by
    simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr (fun e => hp (e ▸ hM))
  have low := sum_le_sum (s := F \ B) (fun M hM =>
      min_nonmark hn _ (cf M (mem_sdiff.mp hM).1))
  have um : (∑ M ∈ F \ B, (n : ℚ) * (((n-1).choose ((n-1)/2) : ℚ) *
      (1 / (n.choose M.card : ℚ)))) = n * ∑ M ∈ F \ B, charge F M := by
    rw [mul_sum]
    refine sum_congr rfl fun M hm' => ?_
    rw [charge, max_weight F ha hp M (mem_sdiff.mp hm').1]
  rw [um] at low
  have mb (M : Finset (Fin n)) (hM : M ∈ B) :
      (n : ℚ) + (if M.card - 1 ∉ I n then if n = 7 then (7 : ℚ)/3 else 16/3 else 0) ≤
        n * (charge F M + charge F (M.erase (lab M))) := by
    obtain ⟨hj,hp'⟩ := ok.2 M hM
    rw [charge, charge, ← mul_add, marked_weight F ha hp M (ok.1 hM) (lab M) hj hp',
        card_erase_of_mem hj]
    exact min_mark hn _ (lt_of_le_of_lt (Nat.sub_le ..) (cf M (ok.1 hM)))
  have high := sum_le_sum mb
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum] at high
  have cost := bill_bound (by omega) F B lab
  have budget := congrArg (fun t : ℚ => (n : ℚ) * t) (decompose ha hm ok)
  unfold nc oddCost
  rcases hn with rfl|rfl
  · simp only [if_true, sum_const, nsmul_eq_mul, card_sdiff_of_subset ok.1] at low high ⊢
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at cost high low budget
    exact_mod_cast (by linarith : 3 * (totalBill F B lab : ℚ) +
      7 * ((B.filter fun M => M.card - 1 ∉ I 7).card : ℚ) + 3 * 0 +
      12 * ((F.card - B.card : ℕ) : ℚ) + 3 * 7 * B.card ≤ 3 * 7 * ((7-1 : ℕ).choose ((7-1)/2) : ℚ))
  · simp only [show (8:ℕ) ≠ 7 by decide, if_false, sum_add_distrib,
      sum_const, nsmul_eq_mul, card_sdiff_of_subset ok.1] at low high ⊢
    have ef : (∑ M ∈ F \ B, (if M.card = 4 then 0 else 1 : ℚ)) =
      (((F \ B).filter fun M => M.card ≠ 4).card : ℚ) := by
      rw [← sum_boole]
      simp
    rw [ef] at low
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at cost high low budget
    rw [← sum_add_distrib] at high
    exact_mod_cast (by linarith : 3 * (totalBill F B lab : ℚ) +
      16 * ((B.filter fun M => M.card - 1 ∉ I 8).card : ℚ) +
      3 * (((F \ B).filter fun M => M.card ≠ 4).card : ℚ) +
      12 * ((F.card - B.card : ℕ) : ℚ) + 3 * 8 * B.card ≤ 3 * 8 * ((8-1 : ℕ).choose ((8-1)/2) : ℚ))

end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

def cells (n : ℕ) := I n ×ˢ (univ : Finset (Fin n))
def pop (B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (x : ℕ × Fin n) := (marked B lab x.2 x.1).card
def flow (B : Finset (Finset (Fin n))) (lab : Finset (Fin n) → Fin n)
    (x : ℕ × Fin n) := (outgoing x.2 x.1 (marked B lab x.2 x.1)).card

theorem flows (hn : n = 7 ∨ n = 8)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) :
    (∑ x ∈ cells n, flow B lab x) ≤ (n-1) * totalBill F B lab ∧
    (∑ x ∈ cells n, pop B lab x) + nc B = B.card ∧
    ∀ x ∈ cells n,
      flow B lab x ≤ (n/2) * bill F B lab x.1 ∧
      (n-1) * pop B lab x * ((n-1).choose ((n-1)/2) - pop B lab x) ≤
        (n-1).choose ((n-1)/2) * flow B lab x := by
  unfold cells pop flow totalBill
  rw [sum_product, sum_product, mul_sum]
  refine ⟨sum_le_sum (fun r hr => charge_total ha ok r (by
    have := mem_range.mp (mem_filter.mp hr).1
    omega)), tally ok, ?_⟩
  rintro ⟨r,j⟩ h
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp (mem_product.mp h).1
  have := mem_range.mp hr
  have eq : max r (n-1-r) = n/2 := by omega
  have eq' : (n-1).choose r = (n-1).choose ((n-1)/2) := by
    rcases hn with rfl|rfl
    · rw [show r = (7-1)/2 by omega]
    · rcases (show r = 3 ∨ r = 4 by omega) with rfl|rfl <;> decide
  have cl := charge_class ha ok j r (by omega)
  rw [eq] at cl
  have lo := (layer_bound j r (by omega) (by omega) _ (marked_sub ok)).1
  rw [eq'] at lo
  exact ⟨cl,lo⟩

theorem choose_marks {h : ℕ} [NeZero n] (F : Finset (Finset (Fin n)))
    (hb : h ≤ (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card) :
    ∃ B : Finset (Finset (Fin n)), ∃ lab : Finset (Fin n) → Fin n,
      labelsOk F B lab ∧ B.card = h := by
  obtain ⟨B,sub,num⟩ := exists_subset_card_eq hb
  have pick (M : Finset (Fin n)) :
      ∃ i : Fin n, M ∈ B → i ∈ M ∧ ∀ N ∈ F, M.erase i ⊆ N → N = M := by
    by_cases hm : M ∈ B
    · obtain ⟨_,i,hi,p⟩ := mem_filter.mp (sub hm)
      exact ⟨i,fun _ => ⟨hi,p⟩⟩
    · exact ⟨0,fun hi => (hm hi).elim⟩
  exact ⟨B,fun M => Classical.choose (pick M),
    ⟨sub.trans (filter_subset _ _),fun M => Classical.choose_spec (pick M)⟩,num⟩

theorem within_budget {r : ℕ} (hr : r ∈ I n) :
    bill F B lab r ≤ totalBill F B lab :=
  single_le_sum (f := bill F B lab) (fun _ _ => Nat.zero_le _) hr

set_option maxHeartbeats 600000 in
lemma cell7 (a d : ℕ) (size : a ≤ 15) (cap : d ≤ 21)
    (iso : 6 * a * (20-a) ≤ 20*d) : 3*a ≤ d := by
  by_cases tiny : a ≤ 10
  · have := Nat.mul_le_mul_left (6*a) (show 10 ≤ 20-a by omega)
    omega
  interval_cases a <;> omega

/-- Seven letters need no finite search. -/
theorem seven (F : Finset (Finset (Fin 7)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 7)))) (hf : F.card = 22) :
    (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card ≤ 14 := by
  by_contra! big
  obtain ⟨B,lab,ok,hb⟩ := choose_marks (h := 15) F big
  have budget := small_budget (.inl rfl) ha (by omega) ok
  rw [hf,hb] at budget
  norm_num [show Nat.choose 6 3 = 20 by decide] at budget
  obtain ⟨hi,eq,lo⟩ := flows (.inl rfl) ha ok
  rw [hb] at eq
  have each (x) (hx : x ∈ cells 7) : 3 * pop B lab x ≤ flow B lab x := by
    have hs := card_le_card (show marked B lab x.2 x.1 ⊆ B from filter_subset _ _)
    have h := (lo x hx).1
    have i := within_budget (F:=F) (B:=B) (lab:=lab) (mem_product.mp hx).1
    exact cell7 _ _ (hs.trans hb.le) (by omega) (lo x hx).2
  have h := sum_le_sum each
  rw [← mul_sum] at h
  omega


variable {α : Type}

theorem minority_flow (S : Finset α) (p d : α → ℕ)
    (hyp : ∀ x ∈ S, 7 * p x * (35 - p x) ≤ 35 * d x)
    (a : ℕ) (cap : ∀ x ∈ S, p x ≤ a) :
    (35-a) * (∑ x ∈ S, p x) ≤ 5 * (∑ x ∈ S, d x) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x hx => ?_
  have h := Nat.mul_le_mul_left (7*p x) (Nat.sub_le_sub_left (cap x hx) 35)
  rw [mul_comm (35-a)]
  linarith only [h, hyp x hx]

set_option maxHeartbeats 600000 in
lemma two_parts (a b x y z c : ℕ) (count : a + b + z = 29)
    (lead : 16 ≤ a) (cost : 3*c + 16*z ≤ 48) (total : x + y ≤ 7*c)
    (first : 7*a*(35-a) ≤ 35*x) (second : (35-b)*b ≤ 5*y) (single : x ≤ 4*c) :
    19 ≤ a ∧ (z = 0 ∨ a = 28) := by
  have p : a*(6+z+b) ≤ 5*x := by
    rw [show 6+z+b = 35-a by omega]; linarith
  rw [show 35-b = 6+z+a by omega] at second
  have r : 6*(29-z) + z*(29-z) + 2*(a*b) ≤ 35*c := by
    rw [show 29-z = a+b by omega]
    nlinarith only [p,second,total]
  have m : 16*b ≤ a*b := Nat.mul_le_mul_right b lead
  have z3 : z ≤ 3 := by omega
  by_cases h : z = 0
  · subst z
    constructor
    · by_contra! h
      have h1 : 16 ≤ a := lead
      interval_cases a <;> simp only [Nat.reduceMul] at * <;> omega
    · exact .inl rfl
  have pa := Nat.mul_le_mul_right (6+z+b) lead
  have e : a + b = 29-z := by omega
  have zp : 1 ≤ z := by omega
  interval_cases z <;> norm_num at r p cost ⊢ <;> first | omega | skip
  have mg := Nat.mul_le_mul_right (7+b) (show 22 ≤ a by omega)
  have ae : 25 ≤ a := by omega
  have ag := Nat.mul_le_mul_right (7+b) (show 26 ≤ a by omega)
  have lg := Nat.mul_le_mul_right (7+b) ae
  have hh : b ≤ 1 := by omega
  interval_cases b <;> simp only [Nat.reduceAdd, Nat.reduceMul] at * <;> omega

set_option maxHeartbeats 600000 in
theorem dominant [DecidableEq α] (S : Finset α) (p d : α → ℕ) (z c : ℕ)
    (count : (∑ x ∈ S, p x) + z = 29) (cost : 3*c + 16*z ≤ 48)
    (total : (∑ x ∈ S, d x) ≤ 7*c)
    (hyp : ∀ x ∈ S, 7 * p x * (35 - p x) ≤ 35 * d x)
    (cap : ∀ x ∈ S, d x ≤ 4*c) :
    ∃ x ∈ S, 19 ≤ p x ∧ (z = 0 ∨ p x = 28) := by
  have large : ∃ x ∈ S, 16 ≤ p x := by
    by_contra! small
    have := minority_flow S p d hyp 15 (fun x hx => Nat.le_of_lt_succ (small x hx))
    omega
  obtain ⟨x,hx,hp⟩ := large
  refine ⟨x,hx,?_⟩
  have eq := add_sum_erase S p hx
  have de := add_sum_erase S d hx
  refine two_parts _ (∑ i ∈ S.erase x, p i) (d x) (∑ i ∈ S.erase x, d i) z c
    (by rw [eq]; exact count) hp cost (by rw [de]; exact total) (hyp x hx) ?_ (cap x hx)
  exact minority_flow _ p d (fun i hi => hyp i (mem_of_mem_erase hi)) _
    (fun i hi => single_le_sum (f := p) (fun _ _ => Nat.zero_le _) hi)

theorem eight (F : Finset (Finset (Fin 8)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 8)))) (hf : F.card = 37)
    (h : 29 ≤ (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card) :
    ∃ (B : Finset (Finset (Fin 8))) (lab : Finset (Fin 8) → Fin 8) (j : Fin 8) (r : ℕ),
      labelsOk F B lab ∧ B.card = 29 ∧ (r = 3 ∨ r = 4) ∧
      19 ≤ (marked B lab j r).card ∧ (nc B = 0 ∨ (marked B lab j r).card = 28) ∧
      3 * (outgoing j r (marked B lab j r)).card + 64 * nc B + 12 * oddCost F B ≤ 192 := by
  obtain ⟨B,lab,ok,hb⟩ := choose_marks F h
  have budget := small_budget (.inr rfl) ha (by omega) ok
  rw [hf,hb] at budget
  norm_num [show Nat.choose 7 3 = 35 by decide] at budget
  obtain ⟨hi,eq,lo⟩ := flows (.inr rfl) ha ok
  rw [hb] at eq
  have each (x) (hx : x ∈ cells 8) : flow B lab x ≤ 4 * totalBill F B lab :=
    (lo x hx).1.trans (Nat.mul_le_mul_left _ (within_budget (mem_product.mp hx).1))
  obtain ⟨⟨r,j⟩,hx,hp,hz⟩ := dominant (cells 8) (pop B lab) (flow B lab) (nc B)
    (totalBill F B lab) eq (by omega) hi (fun x hx => (lo x hx).2) each
  refine ⟨B,lab,j,r,ok,hb,?_,hp,hz,?_⟩
  · obtain ⟨_,a,b⟩ := mem_filter.mp (mem_product.mp hx).1
    change r ≤ 8-1-r+1 at a
    change 8-1-r ≤ r+1 at b
    omega
  · have hh := each (r,j) hx
    change 3 * flow B lab (r,j) + 64 * nc B + 12 * oddCost F B ≤ 192
    omega

end PrivateTags

namespace Triples
open Finset
abbrev Face := Finset (Fin 7)
abbrev Fam := Finset Face

def sep (S T : Fam) : Prop := ∀ s ∈ S, ∀ t ∈ T, ¬ s ⊆ t
def off (S T : Fam) : Prop := sep S T ∧ sep T S ∧ ∀ t ∈ T, t.card ≠ 3
def moved (i j : Fin 7) (a : Face) := UV.compress {i} {j} a
def shift (i j : Fin 7) (S : Fam) := UV.compression {i} {j} S

lemma retained {i j : Fin 7} {S : Fam} {s : Face} (h : s ∈ shift i j S) :
    s ∈ S ∧ moved i j s ∈ S ∨ ∃ a ∈ S, i ∉ a ∧ j ∈ a ∧ s = insert i (a.erase j) := by
  rcases UV.mem_compression.mp h with good|⟨out,a,ha,e⟩
  · exact .inl good
  right
  have neq : UV.compress {i} {j} a ≠ a := fun k => out ((k.symm.trans e) ▸ ha)
  simp only [UV.compress, ite_ne_right_iff, disjoint_singleton_left, singleton_subset_iff] at neq
  refine ⟨a,ha,neq.1.1,neq.1.2,?_⟩
  rw [← e,UV.compress,if_pos ⟨disjoint_singleton_left.mpr neq.1.1, singleton_subset_iff.mpr neq.1.2⟩]
  ext x
  simp only [sup_eq_union,mem_sdiff,mem_union,mem_singleton,mem_insert,mem_erase]
  grind

lemma shifted_mem {i j : Fin 7} {s : Face} (hi : i ∉ s) (hj : j ∈ s) :
    moved i j s = insert i (s.erase j) := by
  rw [moved, UV.compress,if_pos ⟨disjoint_singleton_left.mpr hi, singleton_subset_iff.mpr hj⟩]
  have ne : i ≠ j := by grind
  ext x
  simp only [sup_eq_union,mem_sdiff,mem_union,mem_singleton,mem_insert,mem_erase]
  grind

set_option maxHeartbeats 500000 in
lemma cross {S T : Fam} (i j : Fin 7) (h : sep S T) : sep (shift i j S) (shift j i T) := by
  intro s hs t ht sub
  rcases retained hs with ⟨a,_b⟩|⟨u,hu,iu,ju,rfl⟩ <;>
    rcases retained ht with ⟨c,d⟩|⟨v,hv,jv,iv,rfl⟩
  · exact h s a t c sub
  · by_cases js : j ∈ s
    · have is : i ∉ s := by
        have ne : i ≠ j := by grind
        intro hin
        have := sub hin
        simp [ne] at this
      rw [shifted_mem is js] at _b
      apply h _ _b v hv
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact iv
      · exact (mem_erase.mp ((mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left
          (mem_erase.mp hx).1)).2
    · apply h _ a v hv
      intro x hx
      exact (mem_erase.mp ((mem_insert.mp (sub hx)).resolve_left (by grind))).2
  · have it := sub (mem_insert_self _ _)
    by_cases jt : j ∈ t
    · apply h u hu _ c
      intro x hx
      by_cases eq : x = j
      · exact eq.symm ▸ jt
      exact sub (mem_insert_of_mem (mem_erase.mpr ⟨eq,hx⟩))
    · rw [shifted_mem jt it] at d
      apply h u hu _ d
      intro x hx
      by_cases eq : x = j
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert_of_mem (mem_erase.mpr ⟨by grind,
        sub (mem_insert_of_mem (mem_erase.mpr ⟨eq,hx⟩))⟩)
  · have ne : i ≠ j := by grind
    have := sub (mem_insert_self _ _)
    simp [ne] at this

def wt (S : Fam) : ℕ := ∑ x ∈ S, ∑ i ∈ x, i.val

-- The descent proof adapts Mathlib.Combinatorics.SetFamily.KruskalKatona,
-- Bhavik Mehta and Yaël Dillies, Apache 2.0, using a linear weight.
lemma drop {i j : Fin 7} (h : i < j) {S : Fam} (a : shift i j S ≠ S) :
    wt (shift i j S) < wt S := by
  rw [shift, UV.compression] at a ⊢
  have q : ∀ Q ∈ {A ∈ S | UV.compress {i} {j} A ∉ S}, UV.compress {i} {j} Q ≠ Q := by grind
  have uA : {A ∈ S | UV.compress {i} {j} A ∈ S} ∪ {A ∈ S | UV.compress {i} {j} A ∉ S} = S :=
    filter_union_filter_not_eq _ _
  have ne : {A ∈ S | UV.compress {i} {j} A ∉ S}.Nonempty := by
    contrapose! a
    rw [filter_image, a, image_empty, union_empty]
    rwa [a, union_empty] at uA
  rw [wt, wt, sum_union UV.compress_disjoint]
  conv_rhs => rw [← uA]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  refine sum_lt_sum_of_nonempty ne fun A hA => ?_
  have hh := q _ hA
  simp only [UV.compress, ite_ne_right_iff, disjoint_singleton_left, singleton_subset_iff] at hh
  rw [show UV.compress {i} {j} A = _ from shifted_mem hh.1.1 hh.1.2,
    sum_insert (fun ht => hh.1.1 (mem_erase.mp ht).2)]
  have := add_sum_erase A (fun x : Fin 7 => x.val) hh.1.2
  omega

def packed (S : Fam) := ∀ i j : Fin 7, i < j → shift i j S = S

theorem compress_families (S T : Fam) (sz : ∀ s ∈ S, s.card = 3) (ok : off S T) :
    ∃ A B : Fam, A.card = S.card ∧ B.card = T.card ∧ (∀ s ∈ A, s.card = 3) ∧
      off A B ∧ packed A ∧ ((∃ x ∈ B, x.card = 5) → ∃ y ∈ T, y.card = 5) := by
  by_cases h : packed S
  · exact ⟨S,T,rfl,rfl,sz,ok,h,id⟩
  unfold packed at h
  push Not at h
  obtain ⟨i,j,lt,ne⟩ := h
  have keep (u v : Fin 7) {X : Fam} {x : Face} (hx : x ∈ shift u v X) :
      ∃ a ∈ X, x.card = a.card := by
    rcases UV.mem_compression.mp hx with hs|⟨_,a,ha,rfl⟩
    · exact ⟨x,hs.1,rfl⟩
    · exact ⟨a,ha,UV.card_compress (by simp) _⟩
  have sa : ∀ s ∈ shift i j S, s.card = 3 := by
    intro s hs
    obtain ⟨a,ha,e⟩ := keep i j hs
    exact e.trans (sz _ ha)
  have ob : off (shift i j S) (shift j i T) := by
    refine ⟨cross i j ok.1,cross j i ok.2.1,?_⟩
    intro t ht
    obtain ⟨a,ha,e⟩ := keep j i ht
    rw [e]
    exact ok.2.2 _ ha
  obtain ⟨A,B,ca,cb,ss,oo,pk,fg⟩ := compress_families _ _ sa ob
  refine ⟨A,B,ca.trans (UV.card_compression ..),cb.trans (UV.card_compression ..),ss,oo,pk,?_⟩
  intro hex
  obtain ⟨t,ht,e⟩ := fg hex
  obtain ⟨a,ha,f⟩ := keep j i ht
  exact ⟨a,ha,f.symm.trans e⟩
termination_by wt S
decreasing_by exact drop lt ne

end Triples

namespace Triples
open Finset

abbrev Row := ℕ × List (ℕ × Fin 6)

def rows : List Row := [
  (7,[]),
  (11,[(7,2)]),
  (13,[(11,1)]),
  (14,[(13,0)]),
  (19,[(11,3)]),
  (21,[(19,1), (13,3)]),
  (22,[(21,0), (14,3)]),
  (25,[(21,2)]),
  (26,[(25,0), (22,2)]),
  (28,[(26,1)]),
  (35,[(19,4)]),
  (37,[(35,1), (21,4)]),
  (38,[(37,0), (22,4)]),
  (41,[(37,2), (25,4)]),
  (42,[(41,0), (38,2), (26,4)]),
  (44,[(42,1), (28,4)]),
  (49,[(41,3)]),
  (50,[(49,0), (42,3)]),
  (52,[(50,1), (44,3)]),
  (56,[(52,2)]),
  (67,[(35,5)]),
  (69,[(67,1), (37,5)]),
  (70,[(69,0), (38,5)]),
  (73,[(69,2), (41,5)]),
  (74,[(73,0), (70,2), (42,5)]),
  (76,[(74,1), (44,5)]),
  (81,[(73,3), (49,5)]),
  (82,[(81,0), (74,3), (50,5)]),
  (84,[(82,1), (76,3), (52,5)]),
  (88,[(84,2), (56,5)]),
  (97,[(81,4)]),
  (98,[(97,0), (82,4)]),
  (100,[(98,1), (84,4)]),
  (104,[(100,2), (88,4)]),
  (112,[(104,3)])]

def outside : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 17, 18, 20, 23, 24, 27, 29, 30, 31, 32, 33, 34, 36, 39, 40, 43, 45, 46, 47, 48, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 71, 72, 75, 77, 78, 79, 80, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

def face (x : ℕ) : Face := univ.filter fun i => x.testBit i.val

def legal (r : Row) : Bool :=
  r.2.all fun d => decide (face d.1 = moved d.2.castSucc d.2.succ (face r.1))

def compatible (x y : ℕ) : Bool := (x &&& y != x) && (x &&& y != y)

def probe : List Row → ℕ → List ℕ → List ℕ → Bool
  | [], a, _, T =>
    a < 19 || 29 < a || a + T.length < 31 ||
      (a == 25 && a + T.length == 31 && T.any (fun x => (face x).card == 5))
  | r::rs, a, no, T =>
    a + rs.length + 1 < 19 || 29 < a ||
      (probe rs a (r.1::no) T &&
       (r.2.any (fun p => no.contains p.1) ||
        probe rs (a+1) no (T.filter (compatible r.1))))

set_option maxHeartbeats 2000000 in
theorem checked : probe rows 0 [] outside = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem rules : rows.all legal = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem cover : (rows.map fun r => face r.1).Nodup ∧
    (rows.map fun r => face r.1).toFinset = univ.powersetCard 3 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem exterior : (outside.map face).toFinset = univ.filter (fun x : Face => x.card ≠ 3) := by
  decide +kernel

end Triples

namespace Triples
open Finset

lemma face_mono {x y : ℕ} (eq : x &&& y = x) : face x ⊆ face y := by
  intro i hi
  have h := congrArg (fun a : ℕ => a.testBit i.val) eq
  have m := (mem_filter.mp hi).2
  simp only [Nat.testBit_and, m, Bool.true_and] at h
  exact mem_filter.mpr ⟨mem_univ _,h⟩

def num (S : Fam) (rs : List Row) :=
  ((rs.map fun r => face r.1).filter fun t => decide (t ∈ S)).length

theorem num_start (S : Fam) (sz : ∀ s ∈ S, s.card = 3) : num S rows = S.card := by
  have hh := cover.1.filter (fun t => decide (t ∈ S))
  unfold num
  rw [← List.toFinset_card_of_nodup hh]
  congr 1
  ext t
  have ok : t ∈ S → t ∈ rows.map (fun r => face r.1) := by
    intro ht
    rw [← List.mem_toFinset, cover.2]
    exact mem_powersetCard_univ.mpr (sz _ ht)
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp ok

set_option maxHeartbeats 900000 in
theorem probe_sound (S T : Fam) (pk : packed S) (ok : off S T)
    (lo : 19 ≤ S.card) (hi : S.card ≤ 29) (need : 31 ≤ S.card + T.card)
    (rs : List Row) (a : ℕ) (no ts : List ℕ) (vl : rs.all legal = true)
    (count : a + num S rs = S.card) (out : ∀ x ∈ no, face x ∉ S)
    (sub : T ⊆ (ts.map face).toFinset)
    (ch : probe rs a no ts = true) :
    S.card = 25 ∧ S.card + T.card = 31 ∧ ∃ t ∈ T, t.card = 5 := by
  induction rs generalizing a no ts with
  | nil =>
    have ca : a = S.card := by simpa [num] using count
    subst a
    have small : (ts.map face).toFinset.card ≤ ts.length :=
      by simpa only [List.length_map] using List.toFinset_card_le (ts.map face)
    have room := card_le_card sub
    simp only [probe,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,
      List.any_eq_true] at ch
    rcases ch with bad|⟨⟨eq,bnd⟩,x,hx,hc⟩
    · omega
    have same := eq_of_subset_of_card_le sub (by omega)
    refine ⟨eq,by omega,face x,?_,hc⟩
    rw [same]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  | cons r rs ih =>
    have room : num S (r::rs) ≤ rs.length + 1 := by
      simpa only [num,List.length_map,List.length_cons] using
        (List.length_filter_le (fun t => decide (t ∈ S)) ((r::rs).map fun x => face x.1))
    simp only [probe,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ch
    rcases ch with bad|⟨noBranch,yesBranch⟩
    · omega
    rw [List.all_cons,Bool.and_eq_true] at vl
    by_cases mem : face r.1 ∈ S
    · have h : probe rs (a+1) no (ts.filter (compatible r.1)) = true := by
        rcases yesBranch with skip|h
        · obtain ⟨p,hp,ex⟩ := List.any_eq_true.mp skip
          have e := of_decide_eq_true ((List.all_eq_true.mp vl.1) p hp)
          apply False.elim
          apply out p.1 (List.contains_iff_mem.mp ex)
          rw [e,← pk p.2.castSucc p.2.succ (by simp)]
          exact UV.compress_mem_compression mem
        · exact h
      refine ih (a+1) no _ vl.2 ?_ out ?_ h
      · simp only [num,List.map_cons,List.filter_cons,decide_eq_true mem,if_true,
          List.length_cons] at count ⊢
        omega
      · intro t ht
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub ht))
        refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,?_⟩,rfl⟩)
        have left : r.1 &&& y ≠ r.1 := fun e => ok.1 _ mem _ ht (face_mono e)
        have right : r.1 &&& y ≠ y := fun e => ok.2.1 _ ht _ mem
          (face_mono (show y &&& r.1 = y by rw [Nat.and_comm]; exact e))
        simp [compatible,left,right]
    · refine ih a (r.1::no) ts vl.2 ?_ ?_ sub noBranch
      · simpa [num,mem] using count
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact mem
        · exact out x hx

theorem sharp (S T : Fam) (sz : ∀ s ∈ S, s.card = 3) (ok : off S T)
    (lo : 19 ≤ S.card) (hi : S.card ≤ 29) (need : 31 ≤ S.card + T.card) :
    S.card = 25 ∧ S.card + T.card = 31 ∧ ∃ t ∈ T, t.card = 5 := by
  obtain ⟨A,B,ca,cb,sa,ob,pk,five⟩ := compress_families S T sz ok
  have su : B ⊆ (outside.map face).toFinset := by
    rw [exterior]
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,ob.2.2 _ hx⟩
  obtain ⟨eq,ct,fg⟩ := probe_sound A B pk ob (by omega) (by omega) (by omega)
    rows 0 [] outside rules (by rw [num_start A sa, zero_add]) (by simp) su checked
  exact ⟨by omega,by omega,five fg⟩

end Triples

namespace Triples
open Finset

def thirds (L : Fam) := L.filter fun x => x.card = 3

def UniqueBelow (A B : Fam) : Prop :=
  ∀ y ∈ B, ∀ x ∈ A, ∀ z ∈ A, x ⊂ y → z ⊂ y → x = z

lemma subset_smaller {x y : Face} (h : x ⊆ y) (lt : x.card < y.card) : x ⊂ y :=
  ⟨h,fun g => (not_le.mpr lt) (card_le_card g)⟩

lemma missing3 {L H : Fam} (sm : UniqueBelow L H) {y : Face} (hy : y ∈ H)
    (cy : y.card = 4) : 3 ≤ (y.powersetCard 3 \ L).card := by
  have low : (y.powersetCard 3 ∩ L).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨⟨su,cu⟩,au⟩ := And.imp_left mem_powersetCard.mp (mem_inter.mp hu)
    obtain ⟨⟨sv,cv⟩,av⟩ := And.imp_left mem_powersetCard.mp (mem_inter.mp hv)
    exact sm y hy u au v av (subset_smaller su (by omega)) (subset_smaller sv (by omega))
  have hd := card_sdiff_add_card_inter (y.powersetCard 3) L
  rw [card_powersetCard,cy,show Nat.choose 4 3 = 4 by decide] at hd
  omega

theorem missing5 {L H : Fam} (sm : UniqueBelow L H)
    {u v : Face} (hu : u ∈ H) (hv : v ∈ H) (cu : u.card = 4) (cv : v.card = 4)
    (ne : u ≠ v) : (thirds L).card ≤ 30 := by
  let X := u.powersetCard 3 \ L
  let Y := v.powersetCard 3 \ L
  have cx : 3 ≤ X.card := missing3 sm hu cu
  have cy : 3 ≤ Y.card := missing3 sm hv cv
  have ci : (u ∩ v).card < 4 := by
    rw [← cu]
    exact card_lt_card ⟨inter_subset_left,fun sub => ne
      (eq_of_subset_of_card_le (sub.trans inter_subset_right) (by omega))⟩
  have one : (X ∩ Y).card ≤ 1 := by
    have each (x : Face) (hx : x ∈ X ∩ Y) : x = u ∩ v := by
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      obtain ⟨s1,c1⟩ := mem_powersetCard.mp (mem_sdiff.mp h1).1
      have s2 := (mem_powersetCard.mp (mem_sdiff.mp h2).1).1
      exact eq_of_subset_of_card_le (subset_inter s1 s2) (by omega)
    exact card_le_one.mpr fun x hx z hz => (each x hx).trans (each z hz).symm
  have b := card_union_add_card_inter X Y
  let W := (univ : Face).powersetCard 3
  have sub : thirds L ⊆ W := fun x hx => mem_powersetCard_univ.mpr (mem_filter.mp hx).2
  have full : W.card = 35 := by
    unfold W; rw [card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have outside : X ∪ Y ⊆ W \ thirds L := by
    intro x hx
    rcases mem_union.mp hx with h|h <;>
      exact mem_sdiff.mpr ⟨mem_powersetCard_univ.mpr (mem_powersetCard.mp (mem_sdiff.mp h).1).2,
        fun e => (mem_sdiff.mp h).2 (mem_filter.mp e).1⟩
  have := card_le_card outside
  have := card_sdiff_add_card_eq_card sub
  omega

def isolated (P L : Fam) :=
  ∀ x ∈ P, ∀ y ∈ L, x ⊆ y ∨ y ⊆ x → x = y

theorem consumeMore {G H : Fam} (cap : G.card + H.card = 66)
    (bound : (thirds (G ∩ H)).card ≤ 29) (large : 19 ≤ (thirds (G ∩ H)).card)
    (iso : isolated (G ∩ H) (G ∪ H)) (small : UniqueBelow G (G ∪ H))
    (sm : UniqueBelow (G ∪ H) H) : False := by
  let L := G ∪ H
  let P := G ∩ H
  let R := thirds L
  let S := thirds P
  let T := L.filter fun x => x.card ≠ 3
  have le : P ⊆ L := fun _ hx => mem_union.mpr (.inl (mem_inter.mp hx).1)
  have sepP : IsAntichain (· ⊆ ·) (↑(P ∪ R) : Set Face) := by
    intro x hx y hy ne sub
    rcases mem_union.mp hx with h1|h1 <;> rcases mem_union.mp hy with h2|h2
    · exact ne (iso x h1 y (le h2) (.inl sub))
    · exact ne (iso x h1 y (mem_filter.mp h2).1 (.inl sub))
    · exact ne (iso y h2 x (mem_filter.mp h1).1 (.inr sub)).symm
    · exact ne (eq_of_subset_of_card_le sub
        ((mem_filter.mp h2).2.trans (mem_filter.mp h1).2.symm).le)
  have sp : (P ∪ R).card ≤ 35 := by
    have h := sepP.sperner
    rw [Fintype.card_fin] at h; exact h
  have overlap : P ∩ R = S := by
    ext x
    simp only [R,S,thirds,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,le h.1,h.2⟩⟩
  have cnt := card_union_add_card_inter P R
  rw [overlap] at cnt
  have allsize : L.card + P.card = 66 := (card_union_add_card_inter G H).trans cap
  have rr : R.card + T.card = L.card := card_filter_add_card_filter_not _
  have sc : S.card ≤ 29 := bound
  have sz : ∀ s ∈ S, s.card = 3 := fun _ hs => (mem_filter.mp hs).2
  have alone (s) (hs : s ∈ S) (t) (ht : t ∈ T) : ¬ (s ⊆ t ∨ t ⊆ s) := by
    intro hh
    have eq := iso s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 hh
    exact (mem_filter.mp ht).2 (eq ▸ sz s hs)
  have ok : off S T := ⟨fun s hs t ht h => alone s hs t ht (.inl h),
    fun t ht s hs h => alone s hs t ht (.inr h),fun _ ht => (mem_filter.mp ht).2⟩
  obtain ⟨e,ct,y,hy,cy⟩ := sharp S T sz ok large sc (by omega)
  have sub : y.powersetCard 4 ⊆ T := by
    intro x hx
    obtain ⟨xy,cx⟩ := mem_powersetCard.mp hx
    by_contra absent
    have extend : off S (insert x T) := by
      refine ⟨?_,?_,?_⟩
      · intro s hs t ht
        rcases mem_insert.mp ht with rfl|ht
        · exact fun h => ok.1 s hs y hy (h.trans xy)
        · exact ok.1 s hs t ht
      · intro t ht s hs
        rcases mem_insert.mp ht with rfl|ht
        · have := sz s hs
          exact fun h => by have := card_le_card h; omega
        · exact ok.2.1 t ht s hs
      · intro t ht
        rcases mem_insert.mp ht with rfl|ht
        · omega
        · exact ok.2.2 t ht
    have inc := card_insert_of_notMem absent
    have := (sharp S _ sz extend large sc (by omega)).2.1
    omega
  have one : (y.powersetCard 4 ∩ G).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨⟨su,cu⟩,au⟩ := And.imp_left mem_powersetCard.mp (mem_inter.mp hu)
    obtain ⟨⟨sv,cv⟩,av⟩ := And.imp_left mem_powersetCard.mp (mem_inter.mp hv)
    exact small y (mem_filter.mp hy).1 u au v av (subset_smaller su (by omega))
      (subset_smaller sv (by omega))
  have d := card_sdiff_add_card_inter (y.powersetCard 4) G
  rw [card_powersetCard,cy,show Nat.choose 5 4 = 5 by decide] at d
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (y.powersetCard 4 \ G).card by omega)
  have lift (x) (hx : x ∈ y.powersetCard 4 \ G) : x ∈ H ∧ x.card = 4 :=
    ⟨(mem_union.mp (mem_filter.mp (sub (mem_sdiff.mp hx).1)).1).resolve_left (mem_sdiff.mp hx).2,
      (mem_powersetCard.mp (mem_sdiff.mp hx).1).2⟩
  have fin : R.card ≤ 30 := missing5 sm (lift u hu).1 (lift v hv).1 (lift u hu).2 (lift v hv).2 uv
  have exactT : insert y (y.powersetCard 4) = T := by
    refine eq_of_subset_of_card_le (insert_subset hy sub) ?_
    have ny : y ∉ y.powersetCard 4 := fun yy => by
      have := (mem_powersetCard.mp yy).2
      omega
    rw [card_insert_of_notMem ny, card_powersetCard,cy,show Nat.choose 5 4 = 5 by decide]
    omega
  have pp : P ⊆ S := by
    intro x hx
    refine mem_filter.mpr ⟨hx,?_⟩
    by_contra nt
    have xt : x ∈ T := mem_filter.mpr ⟨le hx,nt⟩
    rw [← exactT] at xt
    have yl : y ∈ L := (mem_filter.mp hy).1
    rcases mem_insert.mp xt with rfl|xx
    · have eq := iso x hx u (mem_union.mpr (.inr (lift u hu).1))
        (.inr (mem_powersetCard.mp (mem_sdiff.mp hu).1).1)
      have := congrArg card eq
      have := (lift u hu).2
      omega
    · have eq := iso x hx y yl (.inl (mem_powersetCard.mp xx).1)
      have := congrArg card eq
      have := (mem_powersetCard.mp xx).2
      omega
  have ltP := card_le_card pp
  omega

end Triples


namespace Triples
open Finset
abbrev Word := Finset (Fin 8)
abbrev Words := Finset Word

def thin (E : Words) :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, (x ⊂ y ∧ x ⊂ z ∨ y ⊂ x ∧ z ⊂ x) → y = z

def proj (j : Fin 8) (w : Word) : Face := univ.filter fun i => j.succAbove i ∈ w
def low (j : Fin 8) (x : Face) : Word := x.map j.succAboveEmb
def high (j : Fin 8) (x : Face) : Word := insert j (low j x)
def gside (j : Fin 8) (E : Words) : Fam := univ.filter fun x => low j x ∈ E
def hside (j : Fin 8) (E : Words) : Fam := univ.filter fun x => high j x ∈ E

variable {j : Fin 8} {x y : Face} {w : Word} {E : Words}

theorem low_proj (j : Fin 8) (w : Word) : low j (proj j w) = w.erase j := by
  ext k
  constructor
  · intro hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    exact mem_erase.mpr ⟨Fin.succAbove_ne j i,(mem_filter.mp hi).2⟩
  · intro hk
    obtain ⟨ne,mem⟩ := mem_erase.mp hk
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ne
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩

lemma low_free (j : Fin 8) (x : Face) : j ∉ low j x := by
  intro h
  obtain ⟨i,_,eq⟩ := mem_map.mp h
  exact Fin.succAbove_ne j i eq

lemma high_proj (hw : j ∈ w) : high j (proj j w) = w := by
  rw [high,low_proj,insert_erase hw]

lemma proj_low (j : Fin 8) (x : Face) : proj j (low j x) = x := by
  apply map_injective j.succAboveEmb
  exact (low_proj j _).trans (erase_eq_of_notMem (low_free j x))

lemma proj_high (j : Fin 8) (x : Face) : proj j (high j x) = x := by
  apply map_injective j.succAboveEmb
  rw [show (proj j (high j x)).map _ = _ from low_proj j (high j x),high,erase_insert (low_free j x)]
  rfl

lemma proj_mono (j : Fin 8) {v w : Word} (h : v ⊆ w) : proj j v ⊆ proj j w :=
  fun _ hm => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hm).2⟩

lemma step (j : Fin 8) (x : Face) : low j x ⊂ high j x :=
  ⟨subset_insert _ _,fun h => low_free j x (h (mem_insert_self _ _))⟩

lemma lift_word (h : y ∈ gside j E ∪ hside j E) :
    ∃ w ∈ E, proj j w = y ∧ low j y ⊆ w ∧ w ⊆ high j y := by
  rcases mem_union.mp h with a|a
  · exact ⟨low j y,(mem_filter.mp a).2,proj_low j y,Subset.rfl,(step j y).1⟩
  · exact ⟨high j y,(mem_filter.mp a).2,proj_high j y,(step j y).1,Subset.rfl⟩

lemma strict_low (sub : x ⊂ y) (p : proj j w = y) (h : low j y ⊆ w) : low j x ⊂ w := by
  refine ⟨(map_subset_map.mpr sub.1).trans h,fun neg => sub.2 ?_⟩
  have hh := proj_mono j neg
  rwa [proj_low,p] at hh

lemma strict_high (sub : x ⊂ y) (p : proj j w = x) (h : w ⊆ high j x) : w ⊂ high j y := by
  refine ⟨h.trans (insert_subset_insert j (map_subset_map.mpr sub.1)),fun neg => sub.2 ?_⟩
  have hh := proj_mono j neg
  rwa [proj_high,p] at hh

theorem projected (ht : thin E) (j : Fin 8) :
    isolated (gside j E ∩ hside j E) (gside j E ∪ hside j E) ∧
    UniqueBelow (gside j E) (gside j E ∪ hside j E) ∧
    UniqueBelow (gside j E ∪ hside j E) (hside j E) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy sub
    obtain ⟨a,b⟩ := mem_inter.mp hx
    have l := (mem_filter.mp a).2
    have u := (mem_filter.mp b).2
    obtain ⟨v,hv,p,d,e⟩ := lift_word hy
    by_contra ne
    rcases sub with h|h
    · have lt : x ⊂ y := ⟨h,fun g => ne (Subset.antisymm h g)⟩
      have eq := ht _ l _ u _ hv (.inl ⟨step j x,strict_low lt p d⟩)
      exact ne ((proj_high j x).symm.trans ((congrArg (proj j) eq).trans p))
    · have lt : y ⊂ x := ⟨h,fun g => ne (Subset.antisymm g h)⟩
      have eq := ht _ u _ l _ hv (.inr ⟨step j x,strict_high lt p e⟩)
      exact ne ((proj_low j x).symm.trans ((congrArg (proj j) eq).trans p))
  · intro y hy x hx z hz lt lt'
    obtain ⟨v,hv,p,d,_⟩ := lift_word hy
    exact map_injective j.succAboveEmb (ht v hv _ (mem_filter.mp hx).2 _ (mem_filter.mp hz).2
      (.inr ⟨strict_low lt p d,strict_low lt' p d⟩))
  · intro y hy x hx z hz lt lt'
    obtain ⟨v,hv,p,_,d⟩ := lift_word hx
    obtain ⟨w,hw,q,_,e⟩ := lift_word hz
    have eq := ht _ (mem_filter.mp hy).2 v hv w hw (.inr ⟨strict_high lt p d,strict_high lt' q e⟩)
    exact p.symm.trans ((congrArg (proj j) eq).trans q)

lemma partition_sides (j : Fin 8) (E : Words) :
    (gside j E).card + (hside j E).card = E.card := by
  have lo : (gside j E).image (low j) = E.filter (fun w => j ∉ w) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,low_free _ _⟩
    · intro hw
      obtain ⟨mem,f⟩ := mem_filter.mp hw
      have eq := (low_proj j w).trans (erase_eq_of_notMem f)
      exact mem_image.mpr ⟨proj j w,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ mem⟩,eq⟩
  have hi : (hside j E).image (high j) = E.filter (fun w => j ∈ w) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,mem_insert_self _ _⟩
    · intro hw
      obtain ⟨mem,f⟩ := mem_filter.mp hw
      have eq := high_proj f
      exact mem_image.mpr ⟨proj j w,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ mem⟩,eq⟩
  have l : Function.Injective (low j) := Function.LeftInverse.injective (g := proj j) (proj_low j)
  have u : Function.Injective (high j) := Function.LeftInverse.injective (g := proj j) (proj_high j)
  rw [← card_image_of_injective _ l,← card_image_of_injective _ u,lo,hi,add_comm]
  exact card_filter_add_card_filter_not _

theorem forbid (ht : thin E) (ce : E.card = 66) (j : Fin 8)
    (small : (thirds (gside j E ∩ hside j E)).card ≤ 29)
    (large : 19 ≤ (thirds (gside j E ∩ hside j E)).card) : False := by
  obtain ⟨hi,hg,hh⟩ := projected ht j
  exact consumeMore ((partition_sides j E).trans ce) small large hi hg hh

end Triples


namespace Triples
open Finset PrivateTags

theorem flip_thin {E : Words} (t : thin E) : thin (E.image (fun x => xᶜ)) := by
  intro x hx y hy z hz h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  simp only [compl_ssubset_compl] at h
  exact congrArg (fun a : Word => aᶜ) (t u hu v hv w hw h.symm)

lemma positions {E M : Words} (j : Fin 8)
    (h : ∀ w ∈ M, j ∈ w ∧ w.card = 4 ∧ w ∈ E ∧ w.erase j ∈ E) :
    M.card ≤ (thirds (gside j E ∩ hside j E)).card := by
  refine card_le_card_of_injOn (proj j) ?_ ?_
  · intro w hw
    obtain ⟨jw,cw,mem,e⟩ := h w hw
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩,?_⟩
    · rwa [low_proj]
    · rwa [high_proj jw]
    · have := congrArg Finset.card (low_proj j w)
      rw [low,card_map,card_erase_of_mem jw,cw] at this
      exact this
  · intro x hx y hy he
    exact (high_proj (h x hx).1).symm.trans ((congrArg (high j) he).trans (high_proj (h y hy).1))

theorem concentrate8 (F B : Words) (lab : Word → Fin 8) (j : Fin 8) (r : ℕ)
    (ha : IsAntichain (· ⊆ ·) (F : Set Word)) (cf : F.card + B.card = 66)
    (ok : labelsOk F B lab)  (hr : r = 3 ∨ r = 4)
    (big : 19 ≤ (marked B lab j r).card) : 30 ≤ (marked B lab j r).card := by
  by_contra! few
  let del (w : Word) := w.erase (lab w)
  let D := B.image del
  let E := F ∪ D
  have priv (x) (hx : x ∈ B) (y) (hy : y ∈ F) (h : del x ⊆ y) : y = x :=
    (ok.2 x hx).2 y hy h
  have inj : Set.InjOn del B := by
    intro x hx y hy e
    exact (priv x hx y (ok.1 hy) (e ▸ erase_subset _ _)).symm
  have cd : D.card = B.card := card_image_of_injOn inj
  have dis : Disjoint F D := by
    refine disjoint_left.mpr ?_
    intro x hx hd
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    exact erase_ne_self.mpr (ok.2 w hw).1 (ha.eq hx (ok.1 hw) (erase_subset _ _))
  have ce : E.card = 66 := (card_union_of_disjoint dis).trans (by omega)
  have pair (x) (hx : x ∈ E) (y) (hy : y ∈ E) (lt : x ⊂ y) : y ∈ B ∧ x = del y := by
    obtain ⟨w,hw,yw⟩ : ∃ w ∈ F, y ⊆ w := by
      rcases mem_union.mp hy with h|h
      · exact ⟨y,h,Subset.rfl⟩
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact ⟨w,ok.1 hw,erase_subset _ _⟩
    rcases mem_union.mp hx with h|h
    · have e := ha.eq h hw (lt.1.trans yw)
      exact (lt.2 (yw.trans e.ge)).elim
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have wz := priv z hz w hw (lt.1.trans yw)
    have hlt := card_lt_card lt
    unfold del at hlt; rw [card_erase_of_mem (ok.2 z hz).1] at hlt
    have eq := eq_of_subset_of_card_le (yw.trans wz.le) (by omega)
    exact eq.symm ▸ (show z ∈ B ∧ del z = del z from ⟨hz,rfl⟩)
  have t : thin E := by
    intro x hx y hy z hz h
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨m,e⟩ := pair _ hx _ hy a
      obtain ⟨p,f⟩ := pair _ hx _ hz b
      exact inj m p (e.symm.trans f)
    · exact (pair _ hy _ hx a).2.trans (pair _ hz _ hx b).2.symm
  have pts (w) (hw : w ∈ marked B lab j r) :
      j ∈ w ∧ w.card = r+1 ∧ w ∈ E ∧ w.erase j ∈ E := by
    obtain ⟨h,e,c⟩ := mem_filter.mp hw
    exact ⟨e ▸ (ok.2 w h).1,c,mem_union.mpr (.inl (ok.1 h)),
      mem_union.mpr (.inr (mem_image.mpr ⟨w,h,by unfold del; rw [e]⟩))⟩
  have recognize (x y : Word) (hx : x ∈ E) (hy : y ∈ E) (lt : x ⊂ y)
      (je : j ∈ y) (rem : y.erase j = x) (size : y.card = r+1) : y ∈ marked B lab j r := by
    obtain ⟨hb,eq⟩ := pair x hx y hy lt
    exact mem_filter.mpr ⟨hb,((erase_inj y je).mp (rem.trans eq)).symm,size⟩
  have hlow (x : Face) : (high j x).erase j = low j x := erase_insert (low_free _ _)
  rcases hr with rfl|rfl
  · refine forbid t ce j (le_trans ?_ (Nat.le_of_lt_succ few)) (big.trans (positions j pts))
    refine card_le_card_of_injOn (high j) ?_ (Function.LeftInverse.injective
      (g := proj j) (proj_high j)).injOn
    intro x hx
    obtain ⟨both,cx⟩ := mem_filter.mp hx
    obtain ⟨l,h⟩ := mem_inter.mp both
    refine recognize _ _ (mem_filter.mp l).2 (mem_filter.mp h).2 (step j x)
      (mem_insert_self _ _) (hlow x) ?_
    rw [high,card_insert_of_notMem (low_free _ _),low,card_map,cx]
  let rev (w : Word) := wᶜ
  have ri : Function.Injective rev := fun x y e => compl_injective e
  let A := E.image rev
  have ca : A.card = 66 := (card_image_of_injective E ri).trans ce
  refine forbid (E:=A) (flip_thin t) ca j (le_trans ?_ (Nat.le_of_lt_succ few)) ?_
  · refine card_le_card_of_injOn (fun x => rev (low j x)) ?_ (ri.comp
      (Function.LeftInverse.injective (g := proj j) (proj_low j))).injOn
    intro x hx
    obtain ⟨both,cx⟩ := mem_filter.mp hx
    obtain ⟨l,h⟩ := mem_inter.mp both
    have inv (x : Word) (mem : x ∈ A) : rev x ∈ E := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp mem
      simpa only [rev,compl_compl] using hv
    refine recognize _ _ (inv _ (mem_filter.mp h).2) (inv _ (mem_filter.mp l).2)
      (compl_ssubset_compl.mpr (step j x)) (mem_compl.mpr (low_free _ _)) ?_ ?_
    · ext i
      simp [rev,high,eq_comm]
    · unfold rev low
      rw [card_compl,Fintype.card_fin,card_map,cx]
  have ne (w : Word) (h : w ∈ marked B lab j 4) : j ∉ wᶜ := by
    exact fun e => mem_compl.mp e (pts w h).1
  let f (w : Word) := rev (w.erase j)
  have back (w : Word) (h : w ∈ marked B lab j 4) : (f w).erase j = rev w := by
    ext i
    by_cases e : i = j
    · subst i
      simp only [rev, notMem_erase, ne w h]
    · simp [f,rev,e]
  have fi : Set.InjOn f (marked B lab j 4) := by
    intro x hx y hy e
    apply ri
    rw [← back x hx,← back y hy,e]
  rw [← card_image_of_injOn fi] at big
  refine big.trans (positions j ?_)
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  obtain ⟨jw,cw,mw,dw⟩ := pts w hw
  refine ⟨mem_compl.mpr (notMem_erase _ _),?_,mem_image.mpr ⟨_,dw,rfl⟩,?_⟩
  · unfold f rev; rw [card_compl,Fintype.card_fin,card_erase_of_mem jw,cw]
  · rw [back w hw]
    exact mem_image.mpr ⟨_,mw,rfl⟩

end Triples

namespace PrivateTags
open Finset

variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}

def active (F : Finset (Finset (Fin n))) :=
  F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M

lemma knownLabels [NeZero n] (F : Finset (Finset (Fin n))) :
    ∃ lab, labelsOk F (active F) lab := by
  have pick (M : Finset (Fin n)) :
      ∃ i : Fin n, M ∈ active F → i ∈ M ∧ ∀ N ∈ F, M.erase i ⊆ N → N = M := by
    by_cases hm : M ∈ active F
    · obtain ⟨_,i,hi,p⟩ := mem_filter.mp hm
      exact ⟨i,fun _ => ⟨hi,p⟩⟩
    exact ⟨0,fun hi => (hm hi).elim⟩
  exact ⟨fun M => Classical.choose (pick M), filter_subset _ _,
    fun M => Classical.choose_spec (pick M)⟩

lemma dense7 (F : Finset (Finset (Fin 7)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 7)))) (hf : F.card = 21)
    (h : 16 ≤ (active F).card) :
    ∃ B lab j, labelsOk F B lab ∧ B.card = 16 ∧
      15 ≤ (marked B lab j 3).card := by
  obtain ⟨B,lab,ok,hb⟩ := choose_marks (h := 16) F h
  have budget := small_budget (.inl rfl) ha (by omega) ok
  rw [hf,hb] at budget
  norm_num [show Nat.choose 6 3 = 20 by decide] at budget
  obtain ⟨hi,eq,lo⟩ := flows (.inl rfl) ha ok
  rw [hb] at eq
  by_contra! fail
  have each (x) (hx : x ∈ cells 7) : 4 * pop B lab x ≤ flow B lab x := by
    have h1 := (lo x hx).1
    have i := within_budget (F:=F) (B:=B) (lab:=lab) (mem_product.mp hx).1
    have r : x.1 = 3 := by
      obtain ⟨_,a,b⟩ := mem_filter.mp (mem_product.mp hx).1
      omega
    have size : pop B lab x ≤ 14 := by
      unfold pop
      rw [r]
      exact Nat.le_of_lt_succ (fail B lab x.2 ok hb)
    have cap : flow B lab x ≤ 24 := by omega
    have iso : 6 * pop B lab x * (20-pop B lab x) ≤ 20*flow B lab x := (lo x hx).2
    generalize pop B lab x = a at size iso ⊢
    interval_cases a <;> omega
  have hh := sum_le_sum each
  rw [← mul_sum] at hh
  omega

theorem thirty {α : Type} [DecidableEq α] (S : Finset α) (p d : α → ℕ) (z c : ℕ)
    (count : (∑ x ∈ S, p x) + z = 30) (cost : 3*c + 16*z ≤ 48)
    (total : (∑ x ∈ S, d x) ≤ 7*c)
    (hyp : ∀ x ∈ S, 7 * p x * (35 - p x) ≤ 35 * d x) :
    ∃ x ∈ S, 19 ≤ p x := by
  have large : ∃ x ∈ S, 17 ≤ p x := by
    by_contra! small
    have := minority_flow S p d hyp 16 (fun x hx => Nat.le_of_lt_succ (small x hx))
    omega
  obtain ⟨x,hx,hp⟩ := large
  refine ⟨x,hx,?_⟩
  by_contra! sm
  have eq := add_sum_erase S p hx
  have de := add_sum_erase S d hx
  have bound := minority_flow (S.erase x) p d (fun i hi => hyp i (mem_of_mem_erase hi))
    (∑ i ∈ S.erase x, p i) (fun i hi => single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) hi)
  have hv := hyp x hx
  generalize p x = a at hp sm eq hv
  generalize (∑ i ∈ S.erase x, p i) = b at eq bound
  have b1 : 9 ≤ b := by omega
  have b2 : b ≤ 13 := by omega
  interval_cases a <;> interval_cases b <;> omega

theorem dense8 (F : Finset (Finset (Fin 8)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 8)))) (hf : F.card = 36)
    (h : 30 ≤ (active F).card) :
    ∃ B lab j r, labelsOk F B lab ∧ B.card = 30 ∧
      (r = 3 ∨ r = 4) ∧ 30 ≤ (marked B lab j r).card := by
  obtain ⟨B,lab,ok,hb⟩ := choose_marks (h := 30) F h
  have budget := small_budget (.inr rfl) ha (by omega) ok
  rw [hf,hb] at budget
  norm_num [show Nat.choose 7 3 = 35 by decide] at budget
  obtain ⟨hi,eq,lo⟩ := flows (.inr rfl) ha ok
  rw [hb] at eq
  obtain ⟨⟨r,j⟩,hx,hp⟩ := thirty (cells 8) (pop B lab) (flow B lab) (nc B)
    (totalBill F B lab) eq (by omega) hi (fun x hx => (lo x hx).2)
  have hr : r = 3 ∨ r = 4 := by
    obtain ⟨_,a,b⟩ := mem_filter.mp (mem_product.mp hx).1
    change r ≤ 8-1-r+1 at a
    change 8-1-r ≤ r+1 at b
    omega
  exact ⟨B,lab,j,r,ok,hb,hr,Triples.concentrate8 F B lab j r ha (by omega) ok hr hp⟩

theorem upper8 (F : Finset (Finset (Fin 8)))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 8)))) (hf : F.card = 37) :
    (active F).card ≤ 28 := by
  by_contra! bad
  obtain ⟨B,lab,j,r,ok,hb,hr,hp,_⟩ := eight F ha hf bad
  have h := Triples.concentrate8 F B lab j r ha (by omega) ok hr hp
  have := card_le_card (show marked B lab j r ⊆ B from filter_subset _ _)
  omega
end PrivateTags

namespace Densely
open Finset
variable {n r : ℕ} {V x y : Finset (Fin n)} {K : Finset (Finset (Fin n))}

def dims (m r : ℕ) : Prop :=
  (m = 6 ∧ r = 3) ∨ (m = 7 ∧ r = 3) ∨ (m = 7 ∧ r = 4)

def piece (V : Finset (Fin n)) (r : ℕ) (x : Finset (Fin n)) :=
  if x.card < r then (V.powersetCard r).filter (x ⊆ ·) else x.powersetCard r

lemma tiny (d : dims V.card r) (sx : x ⊆ V) (ne : x.card ≠ r)
    (cap : (piece V r x).card ≤ 5) :
    4 ≤ (piece V r x).card ∧
      ((x.card + 1 = r ∧ (piece V r x).card = V.card + 1 - r) ∨
       (x.card = r+1 ∧ (piece V r x).card = r+1)) := by
  have le := card_le_card sx
  unfold piece at cap ⊢
  split <;> rename_i h
  · rw [if_pos h] at cap; rw [card_filter_powersetCard_subset x V _ sx h.le] at cap ⊢
    rcases d with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩ <;>
      rw [e] at cap ⊢ <;> interval_cases x.card <;> norm_num [Nat.choose] at *
  · rw [if_neg h] at cap; rw [card_powersetCard] at cap ⊢
    have gt : r+1 ≤ x.card := by omega
    rcases d with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩ <;>
      rw [e] at le <;> interval_cases x.card <;> norm_num [Nat.choose] at *

lemma one_sub (hx : x.card = r+1) (hy : y.card = r+1) (ne : x ≠ y) :
    (x.powersetCard r ∩ y.powersetCard r).card ≤ 1 := by
  have ci : (x ∩ y).card ≤ r := by
    have := card_lt_card (show x ∩ y ⊂ x from
      ⟨inter_subset_left,fun s => ne (eq_of_subset_of_card_le (s.trans inter_subset_right) (by omega))⟩)
    omega
  have key (t) (ht : t ∈ x.powersetCard r ∩ y.powersetCard r) : t = x ∩ y := by
    obtain ⟨a,b⟩ := mem_inter.mp ht
    exact eq_of_subset_of_card_le (subset_inter (mem_powersetCard.mp a).1
      (mem_powersetCard.mp b).1) (ci.trans (mem_powersetCard.mp a).2.ge)
  exact card_le_one.mpr fun u hu v hv => (key u hu).trans (key v hv).symm

lemma one_super (V : Finset (Fin n)) (hx : x.card+1 = r) (hy : y.card+1 = r) (ne : x ≠ y) :
    (((V.powersetCard r).filter (x ⊆ ·)) ∩ ((V.powersetCard r).filter (y ⊆ ·))).card ≤ 1 := by
  have ci : r ≤ (x ∪ y).card := by
    have := card_lt_card (show x ⊂ x ∪ y from
      ⟨subset_union_left,fun s => ne (eq_of_subset_of_card_le (subset_union_right.trans s)
        (by omega)).symm⟩)
    omega
  have key (t) (ht : t ∈ ((V.powersetCard r).filter (x ⊆ ·)) ∩
      ((V.powersetCard r).filter (y ⊆ ·))) : x ∪ y = t := by
    obtain ⟨⟨a,b⟩,c⟩ := And.imp_left mem_filter.mp (mem_inter.mp ht)
    exact eq_of_subset_of_card_le (union_subset b (mem_filter.mp c).2)
      ((mem_powersetCard.mp a).2.le.trans ci)
  exact card_le_one.mpr fun u hu v hv => (key u hu).symm.trans (key v hv)

lemma two_between (V : Finset (Fin n)) (hx : x.card+1 = r) (hy : y.card = r+1) :
    (((V.powersetCard r).filter (x ⊆ ·)) ∩ y.powersetCard r).card ≤ 2 := by
  by_cases sub : x ⊆ y
  · have incl : ((V.powersetCard r).filter (x ⊆ ·)) ∩ y.powersetCard r ⊆
        (y.powersetCard r).filter (x ⊆ ·) := fun _ h =>
      mem_filter.mpr ⟨(mem_inter.mp h).2,(mem_filter.mp (mem_inter.mp h).1).2⟩
    apply (card_le_card incl).trans
    rw [card_filter_powersetCard_subset _ _ _ sub (by omega),
      show y.card-x.card=2 by omega,show r-x.card=1 by omega]
    decide
  have emp : ((V.powersetCard r).filter (x ⊆ ·)) ∩ y.powersetCard r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨a,b⟩ := mem_inter.mp ht
    exact sub ((mem_filter.mp a).2.trans (mem_powersetCard.mp b).1)
  rw [emp,card_empty]
  omega

theorem uniqueOff (d : dims V.card r) (ck : K.card ≤ 5) (sx : x ⊆ V) (sy : y ⊆ V)
    (nx : x.card ≠ r) (ny : y.card ≠ r)
    (hx : piece V r x ⊆ K) (hy : piece V r y ⊆ K) : x = y := by
  by_contra ne
  obtain ⟨a,ax⟩ := tiny d sx nx ((card_le_card hx).trans ck)
  obtain ⟨b,ay⟩ := tiny d sy ny ((card_le_card hy).trans ck)
  have common : (piece V r x ∩ piece V r y).card ≤ 2 := by
    unfold piece
    rcases ax with ⟨x1,_⟩|⟨x1,_⟩ <;> rcases ay with ⟨y1,_⟩|⟨y1,_⟩
    · rw [if_pos (by omega),if_pos (by omega)]
      exact (one_super V x1 y1 ne).trans (by decide)
    · rw [if_pos (by omega),if_neg (by omega)]
      exact two_between V x1 y1
    · rw [if_neg (by omega),if_pos (by omega),inter_comm]
      exact two_between V y1 x1
    · rw [if_neg (by omega),if_neg (by omega)]
      exact (one_sub x1 y1 ne).trans (by decide)
  have := card_le_card (union_subset hx hy)
  have := card_union_add_card_inter (piece V r x) (piece V r y)
  omega

end Densely

namespace Densely
open Finset PrivateTags
variable {n r : ℕ} {j : Fin n} {F B : Finset (Finset (Fin n))}
  {lab : Finset (Fin n) → Fin n} {M N : Finset (Fin n)}

lemma rebuild (h : M.erase j ⊆ N.erase j) (hj : j ∈ N) : M ⊆ N := by
  intro x hx
  by_cases eq : x = j
  · exact eq.symm ▸ hj
  exact (mem_erase.mp (h (mem_erase.mpr ⟨eq,hx⟩))).2

lemma omit_sub (h : M.erase j ⊆ N.erase j) (hj : j ∉ M) : M ⊆ N := by
  rw [erase_eq_of_notMem hj] at h
  exact h.trans (erase_subset _ _)

lemma inj_omit (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) (j : Fin n) :
    Set.InjOn (fun M : Finset (Fin n) => M.erase j) (F : Set (Finset (Fin n))) := by
  intro M hm N hn e
  by_cases hj : j ∈ N
  · exact ha.eq hm hn (rebuild e.le hj)
  exact (ha.eq hn hm (omit_sub e.ge hj)).symm

def rest (j : Fin n) := univ.erase j

lemma inside (j : Fin n) (M : Finset (Fin n)) : M.erase j ⊆ rest j :=
  fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩

lemma apart (ok : labelsOk F B lab) (hN : N ∈ B) (hn : lab N = j)
    (hM : M ∈ F) (L : Finset (Fin n)) (lm : L ⊆ M)
    (only : ∀ w ∈ F, L ⊆ w → w = M)
    (full : L = M ∨ (M ∈ B ∧ L = M.erase (lab M)))
    (comp : N.erase j ⊆ L.erase j ∨ L.erase j ⊆ N.erase j) :
    N.erase j = L.erase j := by
  obtain ⟨i,priv⟩ := ok.2 N hN
  rw [hn] at i priv
  have eq : M = N := by
    rcases comp with s|s
    · exact priv M hM (s.trans ((erase_subset _ _).trans lm))
    · exact (only N (ok.1 hN) (rebuild s i)).symm
  subst M
  rcases full with h|⟨_,h⟩
  · rw [h]
  rw [h,hn,erase_idem]

def avoids (j : Fin n) (r : ℕ) (B : Finset (Finset (Fin n)))
    (lab : Finset (Fin n) → Fin n) :=
  (rest j).powersetCard r \ (marked B lab j r).image (fun M => M.erase j)

lemma missed (ok : labelsOk F B lab)
    (hM : M ∈ F) (L : Finset (Fin n)) (lm : L ⊆ M)
    (only : ∀ w ∈ F, L ⊆ w → w = M)
    (full : L = M ∨ (M ∈ B ∧ L = M.erase (lab M)))
    (ne : (L.erase j).card ≠ r) :
    piece (rest j) r (L.erase j) ⊆ avoids j r B lab := by
  intro a ha
  have facts : a ∈ (rest j).powersetCard r ∧ (a ⊆ L.erase j ∨ L.erase j ⊆ a) := by
    unfold piece at ha
    split at ha
    · exact ⟨(mem_filter.mp ha).1,.inr (mem_filter.mp ha).2⟩
    obtain ⟨s,c⟩ := mem_powersetCard.mp ha
    exact ⟨mem_powersetCard.mpr ⟨s.trans (inside ..),c⟩,.inl s⟩
  refine mem_sdiff.mpr ⟨facts.1,?_⟩
  rintro h
  obtain ⟨N,hN,rfl⟩ := mem_image.mp h
  obtain ⟨b,e,_⟩ := mem_filter.mp hN
  have eq := apart ok b e hM L lm only full facts.2
  exact ne ((congrArg card eq.symm).trans (mem_powersetCard.mp facts.1).2)

lemma piece_info {x y : Finset (Fin n)} (hx : x ⊆ rest j) (h : y ∈ piece (rest j) r x) :
    y ∈ (rest j).powersetCard r ∧ (y ⊆ x ∨ x ⊆ y) := by
  unfold piece at h
  split at h
  · exact ⟨(mem_filter.mp h).1,.inr (mem_filter.mp h).2⟩
  obtain ⟨s,c⟩ := mem_powersetCard.mp h
  exact ⟨mem_powersetCard.mpr ⟨s.trans hx,c⟩,.inl s⟩

lemma unique_label (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (hm : M ∈ B) (hn : N ∈ F)
    (e : N.erase j = (M.erase (lab M)).erase j) : lab M = j := by
  have eq : N = M := by
    by_cases h : j ∈ M
    · apply ha.eq hn (ok.1 hm)
      apply rebuild (j:=j) _ h
      rw [e]
      exact erase_subset_erase _ (erase_subset _ _)
    · exact (ok.2 M hm).2 N hn (omit_sub e.ge (fun a => h (mem_erase.mp a).2))
  subst N
  by_contra ne
  have h := mem_erase.mpr ⟨ne,(ok.2 M hm).1⟩
  rw [e] at h
  exact notMem_erase _ _ (mem_erase.mp h).2

set_option maxHeartbeats 900000 in
theorem picture (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r : ℕ) (d : dims (rest j).card r)
    (hf : F.card = ((rest j).powersetCard r).card + 1)
    (big : ((rest j).powersetCard r).card ≤ (marked B lab j r).card + 5) :
    ∃ y, y ⊆ rest j ∧ y.card ≠ r ∧ (piece (rest j) r y).card ≤ 5 ∧
      F.image (fun M => M.erase j) = insert y ((rest j).powersetCard r) ∧
      ∀ M ∈ B, lab M = j ∧ (M.erase j).card = r := by
  let X := (rest j).powersetCard r
  let K := avoids j r B lab
  let R := F.image (fun M => M.erase j)
  have ck : K.card ≤ 5 := by
    have sub : (marked B lab j r).image (fun M => M.erase j) ⊆ X := by
      intro t ht
      obtain ⟨M,h,rfl⟩ := mem_image.mp ht
      obtain ⟨_,hj,c⟩ := mem_filter.mp (marked_sub ok h)
      exact mem_powersetCard.mpr ⟨inside ..,by rw [card_erase_of_mem hj,c];omega⟩
    unfold K avoids
    rw [card_sdiff_of_subset sub,card_image_of_injOn ((inj_omit ha j).mono
      (show (marked B lab j r : Set (Finset (Fin n))) ⊆ F from
        fun _ hm => ok.1 (mem_filter.mp hm).1))]
    change X.card ≤ (marked B lab j r).card + 5 at big; change X.card - _ ≤ 5; omega
  have cr : R.card = X.card + 1 := (card_image_of_injOn (inj_omit ha j)).trans hf
  have fail : ¬ R ⊆ X := fun h => by have := card_le_card h; omega
  obtain ⟨y,hy,ny⟩ := not_subset.mp fail
  have miss (x) (h : x ∈ R) (out : x ∉ X) :
      x ⊆ rest j ∧ x.card ≠ r ∧ piece (rest j) r x ⊆ K := by
    obtain ⟨M,hm,rfl⟩ := mem_image.mp h
    have ne : (M.erase j).card ≠ r := fun e => out (mem_powersetCard.mpr ⟨inside ..,e⟩)
    exact ⟨inside ..,ne,missed ok hm M Subset.rfl
      (fun w hw le => (ha.eq hm hw le).symm) (.inl rfl) ne⟩
  obtain ⟨sy,cy,py⟩ := miss y hy ny
  have all (x) (sx : x ⊆ rest j) (nx : x.card ≠ r → piece (rest j) r x ⊆ K) :
      x ∈ insert y X := by
    by_cases h : x.card = r
    · exact mem_insert_of_mem (mem_powersetCard.mpr ⟨sx,h⟩)
    exact mem_insert.mpr (.inl (uniqueOff d ck sx sy h cy (nx h) py))
  have eq : R = insert y X := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_insert_of_notMem ny,cr])
    intro x hx
    by_cases h : x ∈ X
    · exact mem_insert_of_mem h
    exact all x (miss x hx h).1 (fun _ => (miss x hx h).2.2)
  have height := (card_le_card py).trans ck
  refine ⟨y,sy,cy,height,eq,?_⟩
  intro M hm
  have pr := (ok.2 M hm).2
  have full : (M.erase (lab M)).erase j ∈ R := by
    rw [eq]
    exact all _ (inside ..) (missed ok (ok.1 hm) _ (erase_subset _ _) pr (.inr ⟨hm,rfl⟩))
  obtain ⟨N,hn,e⟩ := mem_image.mp full
  have mj := unique_label ha ok hm hn e
  refine ⟨mj,?_⟩
  have w : M.erase j ∈ insert y X := eq ▸ (show M.erase j ∈ R from mem_image_of_mem _ (ok.1 hm))
  rcases mem_insert.mp w with my|mx
  · obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (piece (rest j) r y).card by
      have := (tiny d sy cy height).1;omega)
    obtain ⟨tx,cp⟩ := piece_info sy ht
    have tr : t ∈ R := by rw [eq]; exact mem_insert_of_mem tx
    obtain ⟨P,hp,rfl⟩ := mem_image.mp tr
    have eq' := apart ok hm mj hp P Subset.rfl (fun w hw h => (ha.eq hp hw h).symm)
      (.inl rfl) (by rw [my]; exact cp.symm)
    rw [my] at eq'
    exact (congrArg card (my.trans eq')).trans (mem_powersetCard.mp tx).2
  · exact (mem_powersetCard.mp mx).2

end Densely

namespace Densely
open Finset PrivateTags
variable {n r : ℕ} {j : Fin n} {F B : Finset (Finset (Fin n))}
  {lab : Finset (Fin n) → Fin n} {V A y : Finset (Fin n)} {Z : Finset (Finset (Fin n))}

lemma avoiding (d : dims V.card r) (sub : y ⊆ V) (pos : 0 < y.card) :
    ∃ A ⊆ V, A.card = r+2 ∧ ¬ y ⊆ A := by
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have fit : r+2 ≤ (V.erase i).card := by
    rw [card_erase_of_mem (sub hi)]
    unfold dims at d
    omega
  obtain ⟨A,s,c⟩ := exists_subset_card_eq fit
  exact ⟨A,s.trans (erase_subset _ _),c,fun h => notMem_erase _ _ (s (h hi))⟩

lemma avoidingZ (d : dims V.card r) (sub : Z ⊆ V.powersetCard r) (cz : Z.card ≤ 1) :
    ∃ A ⊆ V, A.card = r+2 ∧ ∀ x ∈ Z, ¬ x ⊆ A := by
  by_cases h : Z.Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨sz,c⟩ := mem_powersetCard.mp (sub hz)
    obtain ⟨A,s,ca,b⟩ := avoiding d sz (by unfold dims at d; omega)
    exact ⟨A,s,ca,fun x hx => (card_le_one.mp cz x hx z hz).symm ▸ b⟩
  obtain ⟨A,s,c⟩ := exists_subset_card_eq (show r+2 ≤ V.card by unfold dims at d;omega)
  exact ⟨A,s,c,fun x hx => (h ⟨x,hx⟩).elim⟩

lemma chooseI (d : dims V.card r) (ca : A.card = r+2)
    (sub : Z ⊆ V.powersetCard r) (cz : Z.card ≤ 1)
    (good : ∀ x ∈ Z, x ⊆ A → r = 4) :
    ∃ I ⊆ A, I.card = 4 ∧ ∀ i ∈ I, ∀ x ∈ Z, ¬ x ⊆ A.erase i := by
  by_cases h : ∃ x ∈ Z, x ⊆ A
  · obtain ⟨x,hx,s⟩ := h
    refine ⟨x,s,(mem_powersetCard.mp (sub hx)).2.trans (good _ hx s),?_⟩
    intro i hi y hy k
    rw [card_le_one.mp cz y hy x hx] at k
    exact notMem_erase _ _ (k hi)
  obtain ⟨I,s,c⟩ := exists_subset_card_eq (show 4 ≤ A.card by unfold dims at d;omega)
  exact ⟨I,s,c,fun i _ x hx k => h ⟨x,hx,k.trans (erase_subset _ _)⟩⟩

set_option maxHeartbeats 800000 in
theorem lifted (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r : ℕ) (d : dims (rest j).card r)
    (hf : F.card = ((rest j).powersetCard r).card + 1)
    (big : ((rest j).powersetCard r).card ≤ (marked B lab j r).card + 5)
    (hb : B.card + (rest j).card = ((rest j).powersetCard r).card + 2) :
    (∀ M ∈ F, (M.erase j).card ≤ r+1) ∧
    ∃ A ⊆ rest j, A.card = r+2 ∧ ∃ I ⊆ A, I.card = 4 ∧
      ∀ i ∈ I, ∀ x ∈ (A.erase i).powersetCard r, insert j x ∈ F := by
  obtain ⟨y,sy,cy,cap,eq,all⟩ := picture ha ok j r d hf big
  let V := rest j
  let X := V.powersetCard r
  let K := avoids j r B lab
  let P := piece V r y
  let Z := K \ P
  have desc : 4 ≤ P.card ∧ ((y.card+1 = r ∧ P.card = V.card+1-r) ∨
      (y.card = r+1 ∧ P.card = r+1)) := tiny d sy cy cap
  have source : y ∈ F.image (fun M => M.erase j) := by rw [eq]; exact mem_insert_self _ _
  obtain ⟨Y,hY,ey⟩ := mem_image.mp source
  have pk : P ⊆ K := by
    unfold P
    rw [← ey]
    exact missed ok hY Y Subset.rfl (fun N hn s => (ha.eq hY hn s).symm) (.inl rfl)
      (by rw [ey]; exact cy)
  have kx : K ⊆ X := sdiff_subset
  have zx : Z ⊆ X := sdiff_subset.trans kx
  have ck : K.card + 2 = V.card := by
    have mk : marked B lab j r = B := by
      apply filter_true_of_mem
      intro M hm
      obtain ⟨mj,cm⟩ := all M hm
      have jM := (ok.2 M hm).1
      rw [mj] at jM
      rw [card_erase_of_mem jM] at cm
      have := card_pos.mpr (show M.Nonempty from ⟨_,jM⟩)
      exact ⟨mj,by omega⟩
    have s : B.image (fun M => M.erase j) ⊆ (rest j).powersetCard r := by
      intro x hx
      obtain ⟨M,hm,rfl⟩ := mem_image.mp hx
      exact mem_powersetCard.mpr ⟨inside ..,(all M hm).2⟩
    unfold K avoids V
    rw [mk,card_sdiff_of_subset s,card_image_of_injOn ((inj_omit ha j).mono
      (show (B : Set (Finset (Fin n))) ⊆ F from fun _ h => ok.1 h))]
    unfold dims at d
    omega
  have cz : Z.card ≤ 1 := by
    unfold Z
    rw [card_sdiff_of_subset pk]
    change dims V.card r at d
    unfold dims at d
    omega
  have raise (x) (hx : x ∈ X) (fail : insert j x ∉ F) : x ∈ K := by
    refine mem_sdiff.mpr ⟨hx,?_⟩
    intro h
    obtain ⟨M,hm,rfl⟩ := mem_image.mp h
    have b := (mem_filter.mp hm).1
    have jm := (ok.2 M b).1
    rw [(all M b).1] at jm
    rw [insert_erase jm] at fail
    exact fail (ok.1 b)
  have upper (x) (hx : x ∈ X) (s : x ⊆ y) : insert j x ∈ F := by
    have h : x ∈ F.image (fun M => M.erase j) := by rw [eq]; exact mem_insert_of_mem hx
    obtain ⟨M,hm,rfl⟩ := mem_image.mp h
    by_cases jm : j ∈ M
    · rw [insert_erase jm]; exact hm
    rw [← ey] at s
    have same := ha.eq hm hY (omit_sub s jm)
    exact (cy (by rw [← ey,← same];exact (mem_powersetCard.mp hx).2)).elim
  constructor
  · intro M hm
    have h : M.erase j ∈ insert y X := by rw [← show F.image (fun M => M.erase j) = insert y X from eq]; exact mem_image_of_mem _ hm
    rcases mem_insert.mp h with e|e
    · rw [e];omega
    have := (mem_powersetCard.mp e).2;omega
  have takeA : ∃ A ⊆ V, A.card = r+2 ∧
      (∀ x ∈ Z, x ⊆ A → r = 4) ∧ (∀ x ∈ P, x ⊆ A → insert j x ∈ F) := by
    change dims V.card r at d
    rcases desc.2 with ⟨lo,cp⟩|⟨hi,cp⟩
    · obtain ⟨A,s,c,no⟩ := avoiding d sy (by unfold dims at d;omega)
      refine ⟨A,s,c,?_,?_⟩
      · intro x hx _
        have pos : 0 < Z.card := card_pos.mpr ⟨_,hx⟩
        unfold Z at pos
        rw [card_sdiff_of_subset pk] at pos
        unfold dims at d
        omega
      · intro x hx sx
        unfold P piece at hx
        rw [if_pos (by omega)] at hx
        exact (no ((mem_filter.mp hx).2.trans sx)).elim
    obtain ⟨A,s,c,no⟩ := avoidingZ d zx cz
    refine ⟨A,s,c,fun x hx sx => (no x hx sx).elim,?_⟩
    intro x hx _
    apply upper _ (kx (pk hx))
    unfold P piece at hx
    rw [if_neg (by omega)] at hx
    exact (mem_powersetCard.mp hx).1
  obtain ⟨A,s,c,g,t⟩ := takeA
  obtain ⟨I,si,ci,k⟩ := chooseI d c zx cz g
  refine ⟨A,s,c,I,si,ci,?_⟩
  intro i hi x hx
  obtain ⟨sx,cx⟩ := mem_powersetCard.mp hx
  have xa := sx.trans (erase_subset _ _)
  by_contra fail
  have xk := raise x (mem_powersetCard.mpr ⟨xa.trans s,cx⟩) fail
  exact k i hi x (mem_sdiff.mpr ⟨xk,fun h => fail (t x h xa)⟩) sx

end Densely

namespace Densely
open Finset PrivateTags

-- Credit: @PythonProgrammer77, trim and cofacets from the reduction below.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406480
/-- Private deletions persist in subfamilies containing the marked word. -/
lemma trim {n W m : ℕ} (F : Finset (Finset (Fin n)))
    (big : W + 2 ≤ F.card)
    (many : W - m < (F.filter fun M => ∃ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → N = M).card) :
    ∃ G ⊆ F, G.card = W + 2 ∧
      W - m < (G.filter fun M => ∃ i ∈ M, ∀ N ∈ G, M.erase i ⊆ N → N = M).card := by
  obtain ⟨J,sub,num⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  obtain ⟨G,jg,gf,cg⟩ :=
    exists_subsuperset_card_eq (sub.trans (filter_subset _ _)) (by omega) big
  refine ⟨G,gf,cg,lt_of_lt_of_le (show W-m < J.card by omega) (card_le_card ?_)⟩
  intro M hm
  obtain ⟨_,i,hi,only⟩ := mem_filter.mp (sub hm)
  exact mem_filter.mpr ⟨jg hm,i,hi,fun N hn => only N (gf hn)⟩

lemma cofacets {n w : ℕ} (F : Finset (Finset (Fin n))) (S I : Finset (Fin n))
    (sub : I ⊆ S) (size : I.card = 4) (bound : F.card ≤ w + 2)
    (pairs : ∀ P ∈ I.powersetCard 2, S \ P ∈ F)
    (ext : ∀ i ∈ I, ∀ M ∈ F, ∃ N ∈ F, M ∩ S.erase i ⊆ N ∧ N ⊆ S.erase i) :
    ∃ T : Fin w → Finset (Fin n),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N := by
  let D := (I.powersetCard 2).image fun P => S \ P
  have df : D ⊆ F := by
    intro M h
    obtain ⟨P,hP,rfl⟩ := mem_image.mp h
    exact pairs P hP
  have cd : D.card = 6 := by
    unfold D
    rw [card_image_of_injOn, card_powersetCard, size]
    · decide
    intro P hp Q hq eq
    exact (Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hp).1.trans sub)).symm.trans
      ((congrArg (fun R => S \ R) eq).trans
        (Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hq).1.trans sub)))
  let V := (F \ D) ∪ I.image S.erase
  have cv : V.card ≤ w := by
    have cu := card_union_le (F \ D) (I.image S.erase)
    rw [card_sdiff_of_subset df] at cu
    have ci : (I.image S.erase).card ≤ I.card := card_image_le
    have := card_le_card df
    unfold V
    omega
  let T (j : Fin w) : Finset (Fin n) :=
    if h : j.val < V.card then (V.equivFin.symm ⟨j.val,h⟩).val else univ
  have listed (A) (ha : A ∈ V) : ∃ j, T j = A := by
    let a : V := ⟨A,ha⟩
    let k := V.equivFin a
    refine ⟨⟨k.val,lt_of_lt_of_le k.isLt cv⟩,?_⟩
    change (if h : k.val < V.card then (V.equivFin.symm ⟨k.val,h⟩).val else univ) = A
    rw [dif_pos k.isLt]
    exact congrArg Subtype.val (V.equivFin.symm_apply_apply a)
  have valid (j) (M) (hm : M ∈ F) : ∃ N ∈ F, M ∩ T j ⊆ N ∧ N ⊆ T j := by
    unfold T
    split
    · rename_i h
      rcases mem_union.mp (V.equivFin.symm ⟨j.val,h⟩).property with hF|hI
      · exact ⟨_,(mem_sdiff.mp hF).1,inter_subset_right,Subset.rfl⟩
      obtain ⟨i,hi,e⟩ := mem_image.mp hI
      rw [← e]
      exact ext i hi M hm
    exact ⟨M,hm,inter_subset_left,subset_univ _⟩
  refine ⟨T,?_,?_⟩
  · intro M hm i hi
    by_cases hd : M ∈ D
    · obtain ⟨P,hP,rfl⟩ := mem_image.mp hd
      have hps := (mem_powersetCard.mp hP).1
      obtain ⟨x,hx,avoid⟩ : ∃ x ∈ P, i ∉ S.erase x := by
        by_cases ins : i ∈ S
        · exact ⟨i,Classical.byContradiction fun h => hi (mem_sdiff.mpr ⟨ins,h⟩),notMem_erase _ _⟩
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by rw [(mem_powersetCard.mp hP).2]; decide)
        exact ⟨x,hx,fun h => ins (mem_erase.mp h).2⟩
      obtain ⟨j,hj⟩ := listed _ (mem_union_right _ (mem_image_of_mem S.erase (hps hx)))
      refine ⟨j,?_,by rw [hj]; exact avoid⟩
      rw [hj]
      intro y hy
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hy).2 (e.symm ▸ hx),(mem_sdiff.mp hy).1⟩
    obtain ⟨j,hj⟩ := listed M (mem_union_left _ (mem_sdiff.mpr ⟨hm,hd⟩))
    exact ⟨j,hj.ge,hj.symm ▸ hi⟩
  intro M hm j i hi
  by_cases im : i ∈ M
  · obtain ⟨N,hn,sm,nt⟩ := valid j M hm
    exact ⟨N,hn,sm,fun h => hi (mem_inter.mpr ⟨im,nt h⟩)⟩
  exact ⟨M,hm,inter_subset_left,im⟩

variable {n r w : ℕ} {F B : Finset (Finset (Fin n))}
  {lab : Finset (Fin n) → Fin n} {j : Fin n} {A I : Finset (Fin n)}

def covered (F : Finset (Finset (Fin n))) (w : ℕ) :=
    ∃ T : Fin w → Finset (Fin n),
      (∀ M ∈ F, ∀ i ∉ M, ∃ j, M ⊆ T j ∧ i ∉ T j) ∧
      ∀ M ∈ F, ∀ j, ∀ i ∉ M ∩ T j, ∃ N ∈ F, M ∩ T j ⊆ N ∧ i ∉ N

theorem getCover (cap : ∀ M ∈ F, (M.erase j).card ≤ r+1)
    (s : A ⊆ rest j) (c : A.card = r+2) (si : I ⊆ A) (ci : I.card = 4)
    (up : ∀ i ∈ I, ∀ x ∈ (A.erase i).powersetCard r, insert j x ∈ F)
    (hf : F.card ≤ w+2) : covered F w := by
  have out : j ∉ A := fun h => notMem_erase _ _ (s h)
  apply cofacets F (insert j A) I (si.trans (subset_insert _ _)) ci hf
  · intro P hp
    obtain ⟨pi,cp⟩ := mem_powersetCard.mp hp
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by omega)
    have jp : j ∉ P := fun h => out (si (pi h))
    have eq : insert j A \ P = insert j (A \ P) := by
      ext x
      simp only [mem_sdiff,mem_insert]
      by_cases e : x = j
      · simp [e,jp]
      simp [e]
    rw [eq]
    apply up i (pi hi)
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro x hx
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hi),(mem_sdiff.mp hx).1⟩
    rw [card_sdiff_of_subset (pi.trans si)];omega
  intro i hi M hm
  have ne : j ≠ i := fun e => out (e.symm ▸ si hi)
  have eq : (insert j A).erase i = insert j (A.erase i) := by
    ext x
    simp only [mem_erase,mem_insert]
    by_cases e : x = j
    · simp [e,ne]
    simp [e]
  rw [eq]
  have ca : (A.erase i).card = r+1 := by rw [card_erase_of_mem (si hi)];omega
  by_cases le : A.erase i ⊆ M
  · have t : A.erase i ⊆ M.erase j := fun _ h =>
      mem_erase.mpr ⟨fun e => out (e ▸ (mem_erase.mp h).2),le h⟩
    have eq' := eq_of_subset_of_card_le t ((cap M hm).trans ca.ge)
    refine ⟨M,hm,inter_subset_left,?_⟩
    rw [eq']
    intro x hx
    by_cases e : x = j
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_erase.mpr ⟨e,hx⟩)
  obtain ⟨x,hx,nx⟩ := not_subset.mp le
  have ct : ((A.erase i).erase x).card = r := by rw [card_erase_of_mem hx,ca];omega
  refine ⟨_,up i hi _ (mem_powersetCard.mpr ⟨erase_subset _ _,ct⟩),?_,insert_subset_insert j (erase_subset _ _)⟩
  intro z hz
  obtain ⟨zm,zt⟩ := mem_inter.mp hz
  rcases mem_insert.mp zt with e|za
  · exact mem_insert.mpr (.inl e)
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => nx (e ▸ zm),za⟩)

lemma rest_size (j : Fin n) : (rest j).card = n-1 := by
  rw [rest,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem many_cover (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (ok : labelsOk F B lab) (j : Fin n) (r : ℕ) (d : dims (n-1) r)
    (hf : F.card = w+1) (hw : (n-1).choose r = w)
    (big : w ≤ (marked B lab j r).card + 5)
    (hb : B.card + (n-1) = w + 2) : covered F w := by
  have eq : ((rest j).powersetCard r).card = w := by rw [card_powersetCard,rest_size,hw]
  obtain ⟨cap,A,s,c,I,si,ci,up⟩ := lifted ha ok j r (by rw [rest_size];exact d)
    (by rw [eq];exact hf) (by rw [eq];exact big) (by rw [eq,rest_size];exact hb)
  exact getCover cap s c si ci up (by omega)

theorem heavy (m : ℕ) (hm : m = 6 ∨ m = 7) (F : Finset (Finset (Fin (m+1))))
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))))
    (hf : F.card = m.choose (m/2)+1) (h : m.choose (m/2)-m+2 ≤ (active F).card) :
    covered F (m.choose (m/2)) := by
  rcases hm with rfl|rfl
  · obtain ⟨B,l,j,ok,b,k⟩ := dense7 F ha hf h
    exact many_cover ha ok j 3 (by unfold dims;omega) hf rfl (by change 20 ≤ _; omega)
      (by change B.card + 6 = 20 + 2;omega)
  obtain ⟨B,l,j,r,ok,b,hr,k⟩ := dense8 F ha hf h
  exact many_cover ha ok j r (by unfold dims;omega) hf (by rcases hr with rfl|rfl <;> decide)
    (by change 35 ≤ _;omega) (by change B.card + 7 = 35 + 2;omega)

end Densely

namespace PrivateTags
open Finset
variable {n : ℕ} {F B : Finset (Finset (Fin n))} {lab : Finset (Fin n) → Fin n}
  {M : Finset (Fin n)}

lemma secondMax (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : M ∈ F \ active F) (i) (hi : i ∈ M) :
    ∃ N ∈ F, M.erase i ⊆ N ∧ i ∉ N ∧ M.card ≤ N.card := by
  obtain ⟨hM,no⟩ := mem_sdiff.mp hm
  have ex : ¬ ∀ N ∈ F, M.erase i ⊆ N → N = M := fun h =>
    no (mem_filter.mpr ⟨hM,i,hi,h⟩)
  push Not at ex
  obtain ⟨N,hn,s,e⟩ := ex
  have k : ¬ N ⊆ M := fun h => e (ha.eq hn hM h)
  have ino : i ∉ N := by
    intro h
    apply e
    apply Eq.symm
    apply ha.eq hM hn
    rw [← insert_erase hi]
    exact insert_subset h s
  have lt := card_lt_card (show M.erase i ⊂ N from ⟨s,fun h => k (h.trans (erase_subset _ _))⟩)
  rw [card_erase_of_mem hi] at lt
  exact ⟨N,hn,s,ino,by omega⟩

lemma witness_count (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : M ∈ F \ active F) (S : Finset (Finset (Fin n)))
    (inside : ∀ i ∈ M, ∀ N ∈ F, M.erase i ⊆ N → i ∉ N → M.card ≤ N.card → N ∈ S) :
    M.card ≤ S.card := by
  classical
  have ex (i : Fin n) : ∃ N ∈ insert ∅ S, i ∈ M → M.erase i ⊆ N ∧ i ∉ N ∧ N ∈ S := by
    by_cases hi : i ∈ M
    · obtain ⟨N,hn,s,k,c⟩ := secondMax ha hm i hi
      have h := inside i hi N hn s k c
      exact ⟨N,mem_insert_of_mem h,fun _ => ⟨s,k,h⟩⟩
    exact ⟨_,mem_insert_self _ _,fun e => (hi e).elim⟩
  let f (i) := Classical.choose (ex i)
  have prop (i) (hi : i ∈ M) : M.erase i ⊆ f i ∧ i ∉ f i ∧ f i ∈ S :=
    (Classical.choose_spec (ex i)).2 hi
  apply card_le_card_of_injOn f (fun i hi => (prop i hi).2.2)
  intro i hi j hj e
  by_contra ne
  exact (prop i hi).2.1 (e.symm ▸ (prop j hj).1 (mem_erase.mpr ⟨ne,hi⟩))

def large (F : Finset (Finset (Fin n))) := F.filter fun M => n-2 ≤ M.card

set_option maxHeartbeats 800000 in
lemma least_charge (hn : n = 7 ∨ n = 8) (a : ℕ) (ha : a < n) :
    (4 : ℚ) + (if n-2 ≤ a then ((n-5 : ℕ) : ℚ) else 0) ≤
      (n : ℚ) * (((n-1).choose ((n-1)/2) : ℚ) * (1 / (n.choose a : ℚ))) ∧
    (n : ℚ) + (if n-2 ≤ a then ((n-5 : ℕ) : ℚ) else 0) ≤
      (n : ℚ) * (((n-1).choose ((n-1)/2) : ℚ) * (1 / ((n-1).choose (a-1) : ℚ))) := by
  rcases hn with rfl|rfl <;> interval_cases a <;> norm_num [Nat.choose]

set_option maxHeartbeats 800000 in
lemma large_cost (hn : n = 7 ∨ n = 8)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hm : 1 < F.card) (ok : labelsOk F B lab) :
    4 * (F.card - B.card) + n * B.card + (large F).card * (n-5) ≤
      n * (n-1).choose ((n-1)/2) := by
  let extra (M : Finset (Fin n)) := if n-2 ≤ M.card then ((n-5 : ℕ) : ℚ) else 0
  have hp := no_full ha hm
  have cf (M : Finset (Fin n)) (hM : M ∈ F) : M.card < n := by
    simpa only [Fintype.card_fin] using (card_lt_iff_ne_univ M).mpr (fun e => hp (e ▸ hM))
  have low : (∑ M ∈ F \ B, (4 + extra M)) ≤ n * ∑ M ∈ F \ B, charge F M := by
    rw [mul_sum]
    refine sum_le_sum fun M hM => ?_
    rw [charge, max_weight F ha hp M (mem_sdiff.mp hM).1]
    exact (least_charge hn _ (cf M (mem_sdiff.mp hM).1)).1
  have high : (∑ M ∈ B, ((n : ℚ) + extra M)) ≤
      n * ∑ M ∈ B, (charge F M + charge F (M.erase (lab M))) := by
    rw [mul_sum]
    refine sum_le_sum fun M hM => ?_
    obtain ⟨hj,hp'⟩ := ok.2 M hM
    rw [charge, charge, ← mul_add, marked_weight F ha hp M (ok.1 hM) (lab M) hj hp',
        card_erase_of_mem hj]
    exact (least_charge hn _ (cf M (ok.1 hM))).2
  have pay : (∑ M ∈ F \ B, extra M) + (∑ M ∈ B, extra M) =
      ((large F).card : ℚ) * ((n-5 : ℕ) : ℚ) := by
    rw [sum_sdiff ok.1]
    unfold large extra
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_sdiff_of_subset ok.1] at low
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at high
  have cost := bill_bound (by omega) F B lab
  have nonneg : (0 : ℚ) ≤ totalBill F B lab := by positivity
  have budget := congrArg (fun t : ℚ => (n : ℚ) * t) (decompose ha hm ok)
  exact_mod_cast (by linarith only [low, high, pay, cost, nonneg, budget] :
    4 * ((F.card - B.card : ℕ) : ℚ) + n * (B.card : ℚ) +
      (large F).card * ((n-5 : ℕ) : ℚ) ≤ n * ((n-1).choose ((n-1)/2) : ℚ))

lemma residualSmall (hn : n = 7 ∨ n = 8)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hf : F.card = (n-1).choose ((n-1)/2) + 1)
    (hb : (active F).card = F.card - (n-1)) (hm : M ∈ F \ active F) :
    M.card ≤ n-3 := by
  have ne : NeZero n := ⟨by omega⟩
  obtain ⟨l,ok⟩ := knownLabels F
  have bound := large_cost hn ha (by rcases hn with rfl|rfl <;> rw [hf] <;> decide) ok
  by_contra! fail
  have ml : M ∈ large F := mem_filter.mpr ⟨(mem_sdiff.mp hm).1,by omega⟩
  have hi : M.card ≤ ((large F).erase M).card := by
    apply witness_count ha hm
    intro i hi N hN _ no big
    exact mem_erase.mpr ⟨fun e => no (e.symm ▸ hi),mem_filter.mpr ⟨hN,by omega⟩⟩
  rw [card_erase_of_mem ml] at hi
  rw [hb,hf] at bound
  rcases hn with rfl|rfl <;> norm_num [Nat.choose] at bound <;> omega
end PrivateTags

namespace PrivateTags
open Finset

lemma biggest {F B : Finset (Finset (Fin 8))} {lab : Finset (Fin 8) → Fin 8}
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 8))))
    (hf : F.card = 36) (ok : labelsOk F B lab) (hb : B.card = 29)
    (odd : oddCost F B = 7) :
    ∃ j r, 25 ≤ (marked B lab j r).card ∧ nc B = 0 := by
  have budget := small_budget (.inr rfl) ha (by omega) ok
  rw [hf,hb,odd] at budget
  norm_num [show Nat.choose 7 3 = 35 by decide] at budget
  obtain ⟨hi,eq,lo⟩ := flows (.inr rfl) ha ok
  rw [hb] at eq
  have each (x) (hx : x ∈ cells 8) : flow B lab x ≤ 4 * totalBill F B lab :=
    (lo x hx).1.trans (Nat.mul_le_mul_left _ (within_budget (mem_product.mp hx).1))
  obtain ⟨x,hx,hp,hz⟩ := dominant (cells 8) (pop B lab) (flow B lab) (nc B)
    (totalBill F B lab) eq (by omega) hi (fun x hx => (lo x hx).2) each
  have cap := each x hx
  have bound : 7 * pop B lab x * (35-pop B lab x) ≤ 35 * flow B lab x := (lo x hx).2
  refine ⟨x.2,x.1,?_⟩
  change 25 ≤ pop B lab x ∧ nc B = 0
  generalize pop B lab x = a at hp hz bound ⊢
  constructor
  · by_contra! h
    interval_cases a <;> omega
  rcases hz with h|h
  · exact h
  rw [h] at bound
  omega

variable {F : Finset (Finset (Fin 8))} {M N : Finset (Fin 8)}

lemma separate (five : ∀ M ∈ F \ active F, M.card = 5)
    (sep : ∀ M ∈ F \ active F, ∀ N ∈ F \ active F, M ≠ N → (M ∩ N).card ≤ 3)
    (hm : M ∈ F \ active F) (i : Fin 8) (hi : i ∈ M) (hn : N ∈ F)
    (s : M.erase i ⊆ N) (no : i ∉ N) : N ∈ active F := by
  by_contra h
  have b := sep M hm N (mem_sdiff.mpr ⟨hn,h⟩) (fun e => no (e ▸ hi))
  have le := card_le_card (subset_inter (erase_subset i M) s)
  rw [card_erase_of_mem hi, five M hm] at le
  omega

set_option maxHeartbeats 800000 in
theorem exceptional (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 8))))
    (hf : F.card = 36) (hb : (active F).card = 29)
    (five : ∀ M ∈ F \ active F, M.card = 5)
    (sep : ∀ M ∈ F \ active F, ∀ N ∈ F \ active F, M ≠ N → (M ∩ N).card ≤ 3) :
    False := by
  obtain ⟨lab,ok⟩ := knownLabels F
  have count : (F \ active F).card = 7 := by rw [card_sdiff_of_subset ok.1,hf,hb]
  have odd : oddCost F (active F) = 7 := by
    unfold oddCost
    rw [filter_true_of_mem (fun M hm => show M.card ≠ 4 by rw [five M hm];decide)]
    exact count
  obtain ⟨j,r,high,z⟩ := biggest ha hf ok hb odd
  let G := marked (active F) lab j r
  let S := active F \ G
  have small : S.card ≤ 4 := by
    unfold S G
    rw [card_sdiff_of_subset (show marked (active F) lab j r ⊆ active F from filter_subset _ _)]
    omega
  have max5 (N) (hn : N ∈ active F) : N.card ≤ 5 := by
    have hr : N.card - 1 ∈ I 8 := by
      by_contra no
      have pos := card_pos.mpr (show ((active F).filter fun M => M.card-1 ∉ I 8).Nonempty from
        ⟨N,mem_filter.mpr ⟨hn,no⟩⟩)
      unfold nc at z
      omega
    obtain ⟨_,a,b⟩ := mem_filter.mp hr
    omega
  have common (M) (hm : M ∈ F \ active F) : j ∈ M := by
    by_contra jm
    have h : M.card ≤ S.card := by
      apply witness_count ha hm
      intro i hi N hn s no ge
      have an := separate five sep hm i hi hn s no
      refine mem_sdiff.mpr ⟨an,?_⟩
      intro g
      obtain ⟨_,e,_⟩ := mem_filter.mp g
      obtain ⟨jn,priv⟩ := ok.2 N an
      rw [e] at jn priv
      have sub : M.erase i ⊆ N.erase j :=
        fun x hx => mem_erase.mpr ⟨fun eq => jm (eq ▸ (mem_erase.mp hx).2),s hx⟩
      have eq := eq_of_subset_of_card_le sub (by
        rw [card_erase_of_mem hi, card_erase_of_mem jn, five M hm]
        have := max5 N an
        omega)
      have mn := priv M (mem_sdiff.mp hm).1 (eq.ge.trans (erase_subset _ _))
      exact no (mn ▸ hi)
    rw [five M hm] at h
    omega
  have pick (M) : ∃ N : Finset (Fin 8), M ∈ F \ active F →
      N ∈ S ∧ M.erase j ⊆ N ∧ j ∉ N := by
    by_cases hm : M ∈ F \ active F
    · obtain ⟨N,hn,s,no,_⟩ := secondMax ha hm j (common M hm)
      have an := separate five sep hm j (common M hm) hn s no
      exact ⟨N,fun _ => ⟨mem_sdiff.mpr ⟨an,fun g => no (mem_filter.mp (marked_sub ok g)).2.1⟩,s,no⟩⟩
    exact ⟨∅,fun h => (hm h).elim⟩
  let f (M) := Classical.choose (pick M)
  have prop (M) (hm : M ∈ F \ active F) : f M ∈ S ∧ M.erase j ⊆ f M ∧ j ∉ f M :=
    Classical.choose_spec (pick M) hm
  have sub (M) (hm : M ∈ F \ active F) : M ⊆ insert j (f M) := by
    have h := insert_subset_insert j (prop M hm).2.1
    rwa [insert_erase (common M hm)] at h
  have more : (F \ active F).card ≤ S.card := by
    apply card_le_card_of_injOn f (fun M hm => (prop M hm).1)
    intro M hm N hn e
    by_contra ne
    have both := card_le_card (union_subset (sub M hm) (show N ⊆ insert j (f M) by rw [e];exact sub N hn))
    rw [card_insert_of_notMem (prop M hm).2.2] at both
    have size := max5 (f M) (mem_sdiff.mp (prop M hm).1).1
    have eq := card_union_add_card_inter M N
    rw [five M hm,five N hn] at eq
    have := sep M hm N hn ne
    omega
  omega
end PrivateTags

namespace PrivateTags
open Finset
variable {n : ℕ} {F R : Finset (Finset (Fin n))} {M : Finset (Fin n)}

def blocked (M : Finset (Fin n)) :=
  M.powersetCard (n/2) ∪ (M.powersetCard (n-n/2)).image (fun x => xᶜ)

lemma blocked_size (hn : n = 7 ∨ n = 8) (sm : M.card ≤ n-3) :
    (blocked M).card ≤ (if n = 7 then 5 else 10) ∧
    ((blocked M).card ≥ 10 → M.card = 5) := by
  have le : (blocked M).card ≤ M.card.choose (n/2) + M.card.choose (n-n/2) := by
    unfold blocked
    rw [← card_powersetCard, ← card_powersetCard]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  generalize (blocked M).card = t at le ⊢
  rcases hn with rfl|rfl <;> norm_num at sm <;>
    interval_cases M.card <;> norm_num [Nat.choose] at le ⊢ <;> omega

lemma blocked_count (hn : n = 7 ∨ n = 8) (sm : ∀ M ∈ R, M.card ≤ n-3) :
    (R.biUnion blocked).card ≤ R.card * (if n = 7 then 5 else 10) := by
  apply card_biUnion_le.trans
  have h := sum_le_sum fun M hM => (blocked_size hn (sm M hM)).1
  rw [sum_const,smul_eq_mul] at h
  exact h

lemma tight {R : Finset (Finset (Fin 8))} (sm : ∀ M ∈ R, M.card ≤ 8-3)
    (size : R.card = 7) (low : 70 ≤ (R.biUnion blocked).card) (M) (hm : M ∈ R) :
    M.card = 5 ∧ ∀ N ∈ R, M ≠ N → (M ∩ N).card ≤ 3 := by
  let D := (R.erase M).biUnion blocked
  have cap : D.card ≤ 60 := by
    have h := blocked_count (.inr rfl) (R:=R.erase M) (fun x hx => sm _ (mem_of_mem_erase hx))
    rw [card_erase_of_mem hm,size] at h
    exact h
  have e : R.biUnion blocked = blocked M ∪ D := by
    unfold D
    rw [← biUnion_insert, insert_erase hm]
  have h := card_union_add_card_inter (blocked M) D
  rw [← e] at h
  obtain ⟨c1,c2⟩ := blocked_size (.inr rfl) (sm M hm)
  change (blocked M).card ≤ 10 at c1
  refine ⟨c2 (by omega),?_⟩
  intro N hn ne
  by_contra! big
  obtain ⟨t,s,c⟩ := exists_subset_card_eq (show 4 ≤ (M ∩ N).card by omega)
  have tb : t ∈ blocked M := mem_union_left _ (mem_powersetCard.mpr ⟨s.trans inter_subset_left,c⟩)
  have td : t ∈ D := mem_biUnion.mpr ⟨N,mem_erase.mpr ⟨ne.symm,hn⟩,
    mem_union_left _ (mem_powersetCard.mpr ⟨s.trans inter_subset_right,c⟩)⟩
  have pos := card_pos.mpr (show (blocked M ∩ D).Nonempty from ⟨t,mem_inter.mpr ⟨tb,td⟩⟩)
  omega

theorem color (hn : n = 7 ∨ n = 8)
    (ha : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hf : F.card = (n-1).choose ((n-1)/2) + 1)
    (hb : (active F).card = F.card - (n-1)) :
    ∃ X : Finset (Fin n), X.Nonempty ∧ Xᶜ.Nonempty ∧
      ∀ M ∈ F \ active F, (X \ M).Nonempty ∧ (Xᶜ \ M).Nonempty := by
  let R := F \ active F
  let L := (univ : Finset (Fin n)).powersetCard (n/2)
  have size : R.card = n-1 := by
    unfold R
    rw [card_sdiff_of_subset (show active F ⊆ F from filter_subset _ _),hb,hf]
    rcases hn with rfl|rfl <;> decide
  have sm : ∀ M ∈ R, M.card ≤ n-3 := fun _ hm => residualSmall hn ha hf hb hm
  have fail : ¬ L ⊆ R.biUnion blocked := by
    intro sub
    have h := card_le_card sub
    unfold L at h
    rw [card_powersetCard,card_univ,Fintype.card_fin] at h
    rcases hn with rfl|rfl
    · have c := blocked_count (.inl rfl) sm
      rw [size] at c
      exact (show ¬ Nat.choose 7 (7/2) ≤ (7-1) * (if 7 = 7 then 5 else 10) by decide) (h.trans c)
    have info := tight sm size h
    exact exceptional ha hf (by rw [hb,hf];decide) (fun M hM => (info M hM).1)
      (fun M hM => (info M hM).2)
  obtain ⟨X,hx,no⟩ := not_subset.mp fail
  have cx := (mem_powersetCard.mp hx).2
  have cy : Xᶜ.card = n-n/2 := by rw [card_compl,Fintype.card_fin,cx]
  refine ⟨X,card_pos.mp (by omega),card_pos.mp (by omega),?_⟩
  intro M hm
  have h : M ∈ R := hm
  constructor
  · apply sdiff_nonempty.mpr
    intro sub
    exact no (mem_biUnion.mpr ⟨M,h,mem_union_left _ (mem_powersetCard.mpr ⟨sub,cx⟩)⟩)
  apply sdiff_nonempty.mpr
  intro sub
  exact no (mem_biUnion.mpr ⟨M,h,mem_union_right _ (mem_image.mpr
    ⟨Xᶜ,mem_powersetCard.mpr ⟨sub,cy⟩,compl_compl _⟩)⟩)

end PrivateTags

section
-- Credit: @PythonProgrammer77
-- Source: R. Amzi Jeffs, arXiv:2111.01010v2, closed case of Conjecture 6.2.
-- The general score construction adapts the proof of freeExtension from
-- https://github.com/lefttosolve2/open-math-agents/pull/401068.

open OMA.S_neural_code_max_closed_dimension_grows
open CompleteCodes
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
open Set Module
open scoped Classical

namespace Curve

variable {n k r d : ℕ} {C B : Set (Finset (Fin n))}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Common linear scores whose maximizing letters at each new point
are exactly the members of the corresponding word. -/
def exposed (C B : Set (Finset (Fin n))) (r : ℕ) :=
  ∃ (P : Fin n → E r →ₗ[ℝ] ℝ) (q : Finset (Fin n) → E r),
    ∀ a ∈ C, a ∉ B → ∀ i ∈ a, ∀ j,
      P j (q a) ≤ P i (q a) ∧ (P j (q a) = P i (q a) → j ∈ a)

/-- Any family of exposing scores in r variables suffices for attachment. -/
theorem extend (he : ∅ ∈ B) (nf : Finset.univ ∉ C) (sub : B ⊆ C)
    (h : RealizableIn B d) (free : ∀ a ∈ C, a ∉ B → ∀ b ⊆ a, b ∈ C)
    (scores : exposed C B r) : RealizableIn C (d+r) := by
  obtain ⟨P,p,hp⟩ := scores
  obtain ⟨U,hu,geo⟩ := compactModel he h
  let G := E r
  let X := E d × G
  let L (i : Fin n) := (P i).comp (LinearMap.snd ℝ (E d) G)
  let q (s : Finset (Fin n)) : X := (0,p s)
  have score (s) (hs : s ∈ C) (hb : s ∉ B) (i) (hi : i ∈ s) (j) :
      L j (q s) ≤ L i (q s) ∧ (L j (q s) = L i (q s) → j ∈ s) := hp s hs hb i hi j
  let A (i) := U i ×ˢ ({0} : Set G)
  let R (i : Fin n) := q '' {s | s ∈ C ∧ s ∉ B ∧ i ∈ s}
  let V (i) := convexHull ℝ (A i ∪ R i)
  have cv (i) : Convex ℝ (A i) := (geo i).2.prod (convex_singleton _)
  have cc (i) : IsClosed (V i) :=
    (compactPlus ((geo i).1.prod isCompact_singleton) (cv i)
      (Set.Finite.image q (Set.toFinite _))).isClosed
  have height (i z) (hz : z ∈ A i) (j) : L j z = 0 := by
    change P j z.2 = 0
    rw [show z.2 = 0 from hz.2,map_zero]
  have control (i) (a : Finset (Fin n)) (bad : a ∉ C) :
      V i ⊆ {z | (∀ j, L j z ≤ L i z) ∧ ((∀ j ∈ a, L j z = L i z) → z ∈ A i)} := by
    apply convexHull_min
    · rintro z (hz|⟨s,⟨sc,sb,si⟩,rfl⟩)
      · exact ⟨fun j => le_of_eq ((height i z hz j).trans (height i z hz i).symm),fun _ => hz⟩
      · refine ⟨fun j => (score s sc sb i si j).1,fun ties => ?_⟩
        exact False.elim (bad (free s sc sb a (fun j hj => (score s sc sb i si j).2 (ties j hj))))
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
  have old (x : E d) (i) : (x,(0 : G)) ∈ V i ↔ x ∈ U i := by
    constructor
    · intro hx
      have ties (j) (_ : j ∈ (Finset.univ : Finset (Fin n))) :
          L j (x,0) = L i (x,0) := by change P j 0 = P i 0; simp
      exact ((control i _ nf hx).2 ties).1
    · exact fun hx => subset_convexHull ℝ _ (Or.inl ⟨hx,rfl⟩)
  let e : EuclideanSpace ℝ (Fin (d+r)) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,G,E,finrank_prod])
  refine ⟨fun i => e ⁻¹' V i,?_,fun i =>
    ⟨(cc i).preimage e.toLinearMap.continuous_of_finiteDimensional,
      (convex_convexHull ℝ _).linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    by_cases hb : a ∈ B
    · obtain ⟨x,hx⟩ := (hu a).mp hb
      exact ⟨e.symm (x,0),fun i => by rw [mem_preimage,e.apply_symm_apply,old,hx]⟩
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => hb (eq ▸ he))
    refine ⟨e.symm (q a),fun i => ?_⟩
    rw [mem_preimage,e.apply_symm_apply]
    constructor
    · intro hi
      have le := (control i _ nf hi).1 j
      exact (score a ha hb j hj i).2 (le_antisymm (score a ha hb j hj i).1 le)
    · exact fun hi => subset_convexHull ℝ _ (Or.inr ⟨a,⟨ha,hb,hi⟩,rfl⟩)
  · rintro ⟨x,hx⟩
    let z := e x
    change ∀ i, z ∈ V i ↔ i ∈ a at hx
    by_contra bad
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => bad (eq ▸ sub he))
    have ties (j) (hj : j ∈ a) : L j z = L i z :=
      le_antisymm ((control i a bad ((hx i).mpr hi)).1 j)
        ((control j a bad ((hx j).mpr hj)).1 i)
    have z0 : z.2 = 0 := ((control i a bad ((hx i).mpr hi)).2 ties).2
    have eq : (z.1,(0 : G)) = z := Prod.ext rfl z0.symm
    exact bad (sub ((hu a).mpr ⟨z.1,fun j => by rw [← old,eq,hx]⟩))

end Curve
end

-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401068
-- Opposite blocks of scores save a coordinate when all words added
-- omit a letter in each block.

namespace Curve
open Finset Module
variable {n : ℕ}

def groupTotal (X : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i ∈ X, v i
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [mul_sum]

def panel (X : Finset (Fin n)) := (groupTotal X).prod (groupTotal Xᶜ)

theorem panel_onto (X : Finset (Fin n)) (h : X.Nonempty) (k : Xᶜ.Nonempty) :
    Function.Surjective (panel X) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  intro p
  refine ⟨fun b => (if i = b then p.1 else 0) + (if j = b then p.2 else 0),?_⟩
  apply Prod.ext <;> simp [panel,groupTotal,sum_add_distrib,hi,mem_compl.mp hj]

theorem panel_rank (X : Finset (Fin n)) (h : X.Nonempty) (k : Xᶜ.Nonempty) :
    finrank ℝ (LinearMap.ker (panel X)) = n - 2 := by
  have e := (panel X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (panel_onto X h k)] at e
  simp [finrank_prod] at e
  omega

noncomputable def scorePart (X a : Finset (Fin n)) (i : Fin n) : ℝ :=
  1 - if i ∈ a then 0 else (X.card : ℝ) / ((X \ a).card : ℝ)

theorem sum_part (X a : Finset (Fin n)) (h : (X \ a).Nonempty) :
    ∑ i ∈ X, scorePart X a i = 0 := by
  have p : (0 : ℝ) < (X \ a).card := Nat.cast_pos.mpr (card_pos.mpr h)
  unfold scorePart
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  have ee : X.filter (fun i => i ∉ a) = X \ a := by ext; simp
  have e (i : Fin n) (c : ℝ) : (if i ∈ a then 0 else c) = if i ∉ a then c else 0 := by simp
  simp_rw [e]
  rw [← sum_filter,ee,sum_const,nsmul_eq_mul]
  field_simp
  ring

noncomputable def scores (X a : Finset (Fin n)) (i : Fin n) :=
  if i ∈ X then scorePart X a i else scorePart Xᶜ a i

theorem in_panel (X a : Finset (Fin n)) (h : (X \ a).Nonempty) (k : (Xᶜ \ a).Nonempty) :
    scores X a ∈ LinearMap.ker (panel X) := by
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · change (∑ i ∈ X, scores X a i) = 0
    rw [← sum_part X a h]
    exact sum_congr rfl fun i hi => if_pos hi
  · change (∑ i ∈ Xᶜ, scores X a i) = 0
    rw [← sum_part Xᶜ a k]
    exact sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)

theorem split_scores {C B : Set (Finset (Fin n))}
    (X : Finset (Fin n)) (hx : X.Nonempty) (hk : Xᶜ.Nonempty)
    (miss : ∀ a ∈ C, a ∉ B → (X \ a).Nonempty ∧ (Xᶜ \ a).Nonempty) : exposed C B (n-2) := by
  classical
  let K := LinearMap.ker (panel X)
  let e : E (n-2) ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq _ _ (by
    simp [E,K,panel_rank X hx hk])
  let pt (a : Finset (Fin n)) : K :=
    if h : a ∈ C ∧ a ∉ B then ⟨scores X a,in_panel X a (miss a h.1 h.2).1 (miss a h.1 h.2).2⟩ else 0
  let P (i : Fin n) := (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).comp
    (K.subtype.comp e.toLinearMap)
  refine ⟨P,fun a => e.symm (pt a),?_⟩
  intro a ha hb i hi j
  have pe (b : Fin n) : P b (e.symm (pt a)) = scores X a b := by
    change ((e (e.symm (pt a))) : Fin n → ℝ) b = _
    rw [e.apply_symm_apply,show pt a = _ from dif_pos (And.intro ha hb)]
  have top (k) (mem : k ∈ a) : scores X a k = 1 := by simp [scores,scorePart,mem]
  rw [pe,pe,top _ hi]
  by_cases hj : j ∈ a
  · exact ⟨(top j hj).le,fun _ => hj⟩
  have lt (Y : Finset (Fin n)) (hm : (Y \ a).Nonempty) : scorePart Y a j < 1 := by
    rw [scorePart,if_neg hj]
    have p : 0 < (Y \ a).card := card_pos.mpr hm
    have q : 0 < Y.card := lt_of_lt_of_le p (card_le_card sdiff_subset)
    exact sub_lt_self _ (by positivity)
  have h : scores X a j < 1 := by
    unfold scores
    split
    · exact lt _ (miss a ha hb).1
    · exact lt _ (miss a ha hb).2
  exact ⟨h.le,fun eq => (h.ne eq).elim⟩

end Curve

namespace Curve
open OMA.S_neural_code_max_closed_dimension_grows
open CompleteCodes
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
variable {n d : ℕ}

-- Adapt fewCritical to use the two blocks of scores.
lemma attachGroups {C : Set (Finset (Fin (n+1)))} (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (hi : ∀ s : Finset (Fin (n+1)), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C)
    (H : Finset (Finset (Fin (n+1)))) (hne : H.Nonempty)
    (hm : ∀ M ∈ H, Maximal (· ∈ C) M)
    (rest : ∀ M, Maximal (· ∈ C) M → M ∉ H → ∀ a ⊆ M, a ∈ C)
    (X : Finset (Fin (n+1))) (hx : X.Nonempty) (hy : Xᶜ.Nonempty)
    (miss : ∀ M, Maximal (· ∈ C) M → M ∉ H → (X \ M).Nonempty ∧ (Xᶜ \ M).Nonempty)
    (hd : 2 ≤ d) (card : H.card ≤ d+1) : RealizableIn C (d+(n+1-2)) := by
  let B := {s ∈ C | ∃ M ∈ H, s ⊆ M}
  have sub : B ⊆ C := fun _ hb => hb.1
  obtain ⟨M,hM⟩ := hne
  have be : ∅ ∈ B := ⟨he,M,hM,Finset.empty_subset _⟩
  have mem (N) (hn : N ∈ H) : N ∈ B := ⟨(hm N hn).1,N,hn,Finset.Subset.refl _⟩
  have spec (N) : N ∈ H ↔ Maximal (· ∈ B) N := by
    constructor
    · intro hn
      exact ⟨mem N hn,fun _ hb le => (hm N hn).2 (sub hb) le⟩
    · intro hn
      obtain ⟨T,ht,nt⟩ := hn.1.2
      rwa [Finset.Subset.antisymm nt (hn.2 (mem T ht) nt)]
  have complete (s : Finset (Fin (n+1))) (ne : s ≠ Finset.univ)
      (omitOne : ∀ i ∉ s, ∃ N, Maximal (· ∈ B) N ∧ s ⊆ N ∧ i ∉ N) : s ∈ B := by
    obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
      by_contra! all; exact ne (Finset.eq_univ_of_forall all)
    obtain ⟨N,hN,sn,_⟩ := omitOne j hj
    refine ⟨hi s ne ?_,N,(spec _).mpr hN,sn⟩
    intro i hh
    obtain ⟨T,ht,st,it⟩ := omitOne i hh
    exact ⟨T,hm _ ((spec T).mpr ht),st,it⟩
  have base := maxBound be (fun h => nf (sub h)) H spec complete hd card
  apply extend be nf sub base
  · intro a ha notB t ta
    obtain ⟨N,an,hN⟩ := (Set.toFinite C).exists_le_maximal ha
    exact rest N hN (fun h => notB ⟨ha,N,h,an⟩) t (Finset.Subset.trans ta an)
  apply split_scores X hx hy
  intro a ha notB
  obtain ⟨N,an,hN⟩ := (Set.toFinite C).exists_le_maximal ha
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := miss N hN (fun h => notB ⟨ha,N,h,an⟩)
  exact ⟨⟨i,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1,fun h => (Finset.mem_sdiff.mp hi).2 (an h)⟩⟩,
    ⟨j,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,fun h => (Finset.mem_sdiff.mp hj).2 (an h)⟩⟩⟩
end Curve

open Finset PrivateTags

set_option maxHeartbeats 1000000 in
theorem exceptionalBound : CompleteCodes.H2 := by
  intro m hm C he nf complete F maxF many no
  have ac : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin (m+1)))) := by
    intro A ha B hb ne ab
    exact ne (Finset.Subset.antisymm ab (((maxF _).mp ha).2 ((maxF _).mp hb).1 ab))
  let W := m.choose (m/2)
  change W < F.card at many
  have room : m + 4 ≤ W :=
    CompleteCodes.room m (by omega)
  have low : W-m < (active F).card := by
    by_contra! few
    apply no
    left
    obtain ⟨H,hs,hn,hc,contain⟩ :
        ∃ H ⊆ F, H.Nonempty ∧ H.card ≤ W-m ∧ active F ⊆ H := by
      by_cases ne : (active F).Nonempty
      · exact ⟨_,filter_subset _ _,ne,few,Subset.rfl⟩
      obtain ⟨M,hm'⟩ := card_pos.mp (by omega : 0 < F.card)
      exact ⟨{M},singleton_subset_iff.mpr hm',singleton_nonempty _,by rw [card_singleton]; omega,
        fun N h => (ne ⟨N,h⟩).elim⟩
    refine ⟨H,hs,hn,hc,?_⟩
    intro M hM out i im
    obtain ⟨N,hn',s,ino,_⟩ := secondMax ac
      (mem_sdiff.mpr ⟨hM,fun h => out (contain h)⟩) i im
    exact ⟨N,hn',s,ino⟩
  have exactSize : F.card = W+1 := by
    by_contra h
    obtain ⟨G,gf,cg,lg⟩ := Densely.trim F (by omega : W+2 ≤ F.card) low
    have ag : IsAntichain (· ⊆ ·) (G : Set (Finset (Fin (m+1)))) :=
      fun _ hx _ hy hxy => ac (gf hx) (gf hy) hxy
    apply lg.not_ge
    unfold W at cg ⊢
    rcases hm with rfl|rfl
    · exact seven G ag cg
    exact upper8 G ag cg
  have borderline : (active F).card = W-m+1 := by
    by_contra h
    exact no (.inr (Densely.heavy m hm F ac exactSize (by change W-m+2 ≤ _;omega)))
  obtain ⟨X,x,y,split⟩ := color (n:=m+1) (by omega) ac
    (by rw [Nat.add_sub_cancel];exact exactSize) (by omega)
  refine ⟨W-m+(m+1-2),by change _ < W;omega,?_⟩
  have just (M) (hm' : Maximal (· ∈ C) M) (out : M ∉ active F) :
      M ∈ F \ active F := mem_sdiff.mpr ⟨(maxF M).mpr hm',out⟩
  refine Curve.attachGroups he nf complete (active F) (card_pos.mp (by omega))
    (fun M hM => (maxF M).mp (mem_filter.mp hM).1) ?_ X x y
    (fun M hM out => split M (just M hM out)) (by omega) (by omega)
  intro M hM out a sa
  apply complete a
  · intro e
    exact nf ((eq_univ_of_forall fun i => sa (show i ∈ a by rw [e];exact mem_univ _)) ▸ hM.1)
  intro i hi
  by_cases im : i ∈ M
  · obtain ⟨N,hn,sub,ino,_⟩ := secondMax ac (just M hM out) i im
    exact ⟨N,(maxF N).mp hn,fun j hj =>
      sub (mem_erase.mpr ⟨fun e => hi (e ▸ hj),sa hj⟩),ino⟩
  exact ⟨M,hM,sa,im⟩

end

namespace CompleteCodes
open OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1

/-- No initial realization, irredundancy, or witness-span assumption is
needed for the maximal-intersection-complete part of the question. -/
theorem bound (n : ℕ) (hn : 6 ≤ n) (C : Set (Finset (Fin n)))
    (he : ∅ ∈ C) (nf : Finset.univ ∉ C)
    (complete : ∀ s : Finset (Fin n), s ≠ Finset.univ →
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) → s ∈ C) :
    ∃ d < (n-1).choose ((n-1)/2), RealizableIn C d := by
  classical
  obtain _ | m := n
  · omega
  rw [Nat.add_sub_cancel]
  let F := Finset.univ.filter (fun M => Maximal (· ∈ C) M)
  have hm (M) : M ∈ F ↔ Maximal (· ∈ C) M := by simp [F]
  have big := room m (by omega)
  by_cases few : F.card ≤ m.choose (m/2)
  · exact ⟨m.choose (m/2)-1,by omega,maxBound he nf F hm complete (by omega) (by omega)⟩
  have many := Nat.lt_of_not_ge few
  by_cases small : m = 6 ∨ m = 7
  · by_contra bad
    apply bad
    apply exceptionalBound m small C he nf complete F hm many
    intro cert
    exact bad (fromCertificate m _ big C he nf F hm complete cert)
  apply fromCertificate m _ big C he nf F hm complete
  apply OtherSizes.main countDeletions selectTags m (by omega) (by omega) (by omega) F _ many
  intro A ha B hb ne ab
  exact ne (Finset.Subset.antisymm ab (((hm _).mp ha).2 ((hm _).mp hb).1 ab))
end CompleteCodes

theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1.H1 := by
  intro n hn C he _ nf complete _ _ _ _ _ _ _ _
  obtain ⟨d,lt,model⟩ := CompleteCodes.bound n hn C he nf complete
  exact ⟨d,lt_of_lt_of_le lt (le_max_right _ _),model⟩
