import OMAReductions.R_wp_novikov_conjecture_R1

-- Credit: @Qwert-ly

noncomputable section
open OMA.S_wp_novikov_conjecture OMA.R_wp_novikov_conjecture_R1
open scoped ContinuousMap unitInterval

namespace NovikovStraightening

/-! We use homogeneous coordinates upstairs. The topology is the final topology
for the cells, including the degenerate ones. -/

section Realization
open CategoryTheory Opposite Topology
open scoped Simplicial

abbrev Ix (n : SimplexCategory) := Fin (n.len + 1)
abbrev D (n : SimplexCategory) := ↥(stdSimplex ℝ (Ix n))
abbrev RepData (G : Type) := Σ n : SimplexCategory, (Ix n → G) × D n

inductive Glue (G : Type) : RepData G → RepData G → Prop where
  | along {m n : SimplexCategory} (f : m ⟶ n) (a : Ix n → G) (x : D m) :
      Glue G ⟨m, a ∘ f, x⟩ ⟨n, a, stdSimplex.map f x⟩

def Total (G : Type) := Quot (Glue G)

variable {G : Type} {m n : SimplexCategory}

def cell (n : SimplexCategory) (a : Ix n → G) (x : D n) : Total G :=
  Quot.mk (Glue G) ⟨n, a, x⟩

lemma along (f : m ⟶ n) (a : Ix n → G) (x : D m) :
    cell m (a ∘ f) x = cell n a (stdSimplex.map f x) :=
  Quot.sound (Glue.along f a x)

lemma cells (y : Total G) : ∃ n a x, cell n a x = y := by
  refine Quot.inductionOn (show Quot (Glue G) from y) ?_
  rintro ⟨n,a,x⟩
  exact ⟨n,a,x,rfl⟩

instance totalTopology : TopologicalSpace (Total G) where
  IsOpen U := ∀ n (a : Ix n → G), IsOpen (cell n a ⁻¹' U)
  isOpen_univ := fun _ _ => isOpen_univ
  isOpen_inter := fun _ _ h k n a => (h n a).inter (k n a)
  isOpen_sUnion := by
    intro S h n a
    rw [Set.preimage_sUnion]
    exact isOpen_iUnion fun U => isOpen_iUnion fun hu => h U hu n a

lemma contCell (n : SimplexCategory) (a : Ix n → G) : Continuous (cell n a) :=
  continuous_def.mpr fun _ h => h n a

variable {Y : Type} [TopologicalSpace Y]

def descend (b : ∀ n : SimplexCategory, (Ix n → G) → D n → Y)
    (nat : ∀ {m n : SimplexCategory} (f : m ⟶ n) a x,
      b m (a ∘ f) x = b n a (stdSimplex.map f x))
    (cont : ∀ n a, Continuous (b n a)) : C(Total G, Y) where
  toFun := show Quot (Glue G) → Y from Quot.lift (fun z : RepData G => b z.1 z.2.1 z.2.2) (by
    intro v w h
    cases h with
    | along f a x => exact nat f a x)
  continuous_toFun := continuous_def.mpr fun U h n a => h.preimage (cont n a)

variable [Group G]

def translate (g : G) : C(Total G, Total G) :=
  descend (fun n a => cell n (fun i => g * a i))
    (fun f a x => along f (fun i => g * a i) x) (fun _ _ => contCell _ _)

instance totalAction : MulAction G (Total G) where
  smul := fun g y => translate g y
  one_smul := by
    intro y
    obtain ⟨n,a,x,rfl⟩ := cells y
    change cell n (fun i => (1 : G) * a i) x = _
    simp
  mul_smul := by
    intro g h y
    obtain ⟨n,a,x,rfl⟩ := cells y
    change cell n (fun i => g * h * a i) x = cell n (fun i => g * (h * a i)) x
    simp only [mul_assoc]

lemma smulCell (g : G) (a : Ix n → G) (x : D n) :
    g • cell n a x = cell n (fun i => g * a i) x := rfl

abbrev Ar (G : Type) [Group G] (n : SimplexCategory) :=
  ComposableArrows (SingleObj G) n.len

def arrows (n : SimplexCategory) (a : Ix n → G) : Ar G n where
  obj := fun _ => SingleObj.star G
  map := fun {i j} _ => (a j)⁻¹ * a i
  map_id := by
    intro i
    change (a i)⁻¹ * a i = 1
    exact inv_mul_cancel _
  map_comp := by
    intro i j k f g
    change (a k)⁻¹ * a i = ((a k)⁻¹ * a j) * ((a j)⁻¹ * a i)
    group

def labels (n : SimplexCategory) (s : Ar G n) (i : Ix n) : G :=
  (s.map (homOfLE (show (0 : Ix n) ≤ i from Fin.zero_le i)) : G)⁻¹

lemma arrows_labels (s : Ar G n) : arrows n (labels n s) = s := by
  apply extArr
  intro i j f
  let h : (0 : Ix n) ⟶ i := homOfLE (Fin.zero_le i)
  have e : homOfLE (Fin.zero_le j) = h ≫ f := Subsingleton.elim _ _
  change (labels n s j)⁻¹ * labels n s i = (s.map f : G)
  unfold labels
  rw [e, CategoryTheory.Functor.map_comp, SingleObj.comp_as_mul, inv_inv]
  change ((s.map f : G) * (s.map h : G)) * (s.map h : G)⁻¹ = _
  group

lemma labels_arrows (a : Ix n → G) (x : D n) :
    cell n (labels n (arrows n a)) x = (a 0)⁻¹ • cell n a x := by
  rw [smulCell]
  refine congrArg (fun b => cell n b x) (funext fun i => ?_)
  change ((a i)⁻¹ * a 0)⁻¹ = _
  simp

abbrev baseCell (n : SimplexCategory) (s : Ar G n) : Simplex (BG G) n.len :=
  (BG G).toSSetObjEquiv (op n)
    ((sSetTopAdj.unit.app (nerve (SingleObj G))).app (op n) s)

lemma arrows_nat (f : m ⟶ n) (a : Ix n → G) :
    arrows m (a ∘ f) = (nerve (SingleObj G)).map f.op (arrows n a) := by
  apply extArr
  exact fun _ _ _ => rfl

def proj (G : Type) [Group G] : C(Total G, BG G) :=
  descend (fun n a => baseCell n (arrows n a)) (by
    intro m n f a x
    rw [arrows_nat]
    exact cellNat (nerve (SingleObj G)) f _ _) (fun _ _ => ContinuousMap.continuous _)

lemma projCell (a : Ix n → G) (x : D n) :
    proj G (cell n a x) = baseCell n (arrows n a) x := rfl

lemma proj_smul (g : G) (y : Total G) : proj G (g • y) = proj G y := by
  obtain ⟨n,a,x,rfl⟩ := cells y
  rw [smulCell, projCell, projCell]
  have e : arrows n (fun i => g * a i) = arrows n a := by
    apply extArr
    intro i j f
    change (g * a j)⁻¹ * (g * a i) = (a j)⁻¹ * a i
    group
  rw [e]

lemma proj_surj : Function.Surjective (proj G) := by
  intro y
  obtain ⟨n,s,x,h⟩ := realizationCover (nerve (SingleObj G)) y
  refine ⟨cell n (labels n s) x, ?_⟩
  rw [projCell]
  exact (congrArg (fun t : Ar G n => baseCell n t x) (arrows_labels s)).trans h

lemma factor (b : C(Total G, Y)) (inv : ∀ (g : G) y, b (g • y) = b y) :
    ∃ c : C(BG G, Y), ∀ y, c (proj G y) = b y := by
  let B := nerve (SingleObj G)
  let a : ∀ n : SimplexCategory, B.obj (op n) → Simplex Y n.len :=
    fun n s => b.comp ⟨cell n (labels n s), contCell _ _⟩
  have nat {m n : SimplexCategory} (f : m ⟶ n) (s : B.obj (op n)) (x : D m) :
      a m (B.map f.op s) x = a n s (stdSimplex.map f x) := by
    change b (cell m (labels m (B.map f.op s)) x) =
      b (cell n (labels n s) (stdSimplex.map f x))
    have e : B.map f.op s = arrows m (labels n s ∘ f) := by
      symm
      rw [arrows_nat]
      exact congrArg (B.map f.op) (arrows_labels s)
    rw [e, labels_arrows, inv, along]
  obtain ⟨c,h⟩ := descendAny B a nat
  refine ⟨c,fun y => ?_⟩
  obtain ⟨n,u,x,rfl⟩ := cells y
  rw [projCell]
  refine (h n (arrows n u) x).trans ?_
  change b (cell n (labels n (arrows n u)) x) = _
  rw [labels_arrows, inv]

lemma proj_fiber {y z : Total G} :
    proj G y = proj G z ↔ y ∈ MulAction.orbit G z := by
  constructor
  · intro e
    let : TopologicalSpace (Set (Total G)) := ⊤
    let b : C(Total G, Set (Total G)) := ⟨MulAction.orbit G, continuous_top⟩
    obtain ⟨c,h⟩ := factor b (fun g t => MulAction.orbit_smul g t)
    apply MulAction.orbit_eq_iff.mp
    exact (h y).symm.trans ((congrArg c e).trans (h z))
  · rintro ⟨g,rfl⟩
    exact proj_smul g z

lemma proj_quotient : IsQuotientMap (proj G) := by
  refine ⟨isCoinducing_iff.mpr ?_, proj_surj⟩
  intro U
  refine ⟨fun h => ?_, fun h => h.preimage (proj G).continuous⟩
  let b : C(Total G, Prop) := ⟨fun y => proj G y ∈ U, continuous_Prop.mpr h⟩
  obtain ⟨c,hc⟩ := factor b (by
    intro g y
    change (proj G (g • y) ∈ U) = (proj G y ∈ U)
    rw [proj_smul])
  have e : {z | c z} = U := by
    ext z
    obtain ⟨y,rfl⟩ := proj_surj z
    exact Iff.of_eq (hc y)
  rw [← e]
  exact continuous_Prop.mp c.continuous

/-! A sheet is detected by a strict majority near the beginning of a word.
The witnessing positions need not be consecutive. This makes the criterion
invariant under both subdivision of a letter and insertion of zero weights. -/

open scoped Classical

def mass (x : D n) (S : Set (Ix n)) : ℝ :=
  ∑ i : Ix n with i ∈ S, x.val i

lemma mass_le (x : D n) {S T : Set (Ix n)} (h : S ⊆ T) : mass x S ≤ mass x T := by
  unfold mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.monotone_filter_right _ (fun _ _ hi => h hi)
  · exact fun i _ _ => x.property.1 i

lemma mass_map (f : m ⟶ n) (x : D m) (S : Set (Ix n)) :
    mass (stdSimplex.map f x) S = mass x (f ⁻¹' S) := by
  unfold mass
  change (∑ i : Ix n with i ∈ S, (FunOnFinite.linearMap ℝ ℝ f x.val) i) = _
  simp only [FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp

def other (a : Ix n → G) (g : G) (S : Set (Ix n)) : Set (Ix n) :=
  {i | a i ≠ g ∧ ∃ j ∈ S, i ≤ j}

def lead (a : Ix n → G) (g : G) (r : ℝ) (x : D n) : Prop :=
  ∃ S : Set (Ix n), (∀ i ∈ S, a i = g) ∧ r < mass x S ∧ mass x (other a g S) < r

omit [Group G] in
lemma lead_nat (f : m ⟶ n) (a : Ix n → G) (g : G) (r : ℝ) (x : D m) :
    lead (a ∘ f) g r x ↔ lead a g r (stdSimplex.map f x) := by
  constructor
  · rintro ⟨S,hS,h,k⟩
    refine ⟨f '' S, ?_, ?_, ?_⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact hS i hi
    · rw [mass_map]
      exact h.trans_le (mass_le x (Set.subset_preimage_image _ _))
    · rw [mass_map]
      refine lt_of_le_of_lt (mass_le x ?_) k
      rintro i ⟨hi,_,⟨j,hj,rfl⟩,hij⟩
      refine ⟨hi,j,hj,?_⟩
      by_contra! e
      have eq := le_antisymm hij (f.toOrderHom.monotone e.le)
      exact hi ((congrArg a eq).trans (hS j hj))
  · rintro ⟨S,hS,h,k⟩
    rw [mass_map] at h k
    refine ⟨f ⁻¹' S,fun i hi => hS (f i) hi,h,lt_of_le_of_lt (mass_le x ?_) k⟩
    rintro i ⟨hi,j,hj,hij⟩
    exact ⟨hi,f j,hj,f.toOrderHom.monotone hij⟩

omit [Group G] in
lemma lead_cont (a : Ix n → G) (g : G) (r : ℝ) : Continuous (lead a g r) := by
  have c (S : Set (Ix n)) : Continuous (fun x : D n => mass x S) := by
    unfold mass
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val
  apply continuous_Prop.mpr
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨S,hS,h,k⟩
  exact ⟨{t | r < mass t S} ∩ {t | mass t (other a g S) < r},
    fun _ ht => ⟨S,hS,ht.1,ht.2⟩,
    (isOpen_lt continuous_const (c S)).inter (isOpen_lt (c _) continuous_const),h,k⟩

def sheet (g : G) (r : ℝ) : C(Total G, Prop) :=
  descend (fun _ a => lead a g r) (fun f a x => propext (lead_nat f a g r x))
    (fun _ a => lead_cont a g r)

omit [Group G] in
lemma sheet_unique {g h : G} {r : ℝ} {y : Total G}
    (p : sheet g r y) (q : sheet h r y) : g = h := by
  obtain ⟨n,a,x,rfl⟩ := cells y
  change lead a g r x at p
  change lead a h r x at q
  obtain ⟨S,hS,u,v⟩ := p
  obtain ⟨T,hT,w,z⟩ := q
  by_contra e
  by_cases b : ∀ i ∈ S, ∃ j ∈ T, i ≤ j
  · exact (not_lt_of_ge (mass_le x (S := S) (T := other a h T)
      (fun i hi => ⟨by rw [hS i hi]; exact e,b i hi⟩))) (z.trans u)
  · push Not at b
    obtain ⟨i,hi,k⟩ := b
    exact (not_lt_of_ge (mass_le x (S := T) (T := other a g S)
      (fun j hj => ⟨by rw [hT j hj]; exact Ne.symm e,i,hi,(k j hj).le⟩))) (v.trans w)

lemma sheet_mul (k : G) {g : G} {r : ℝ} {y : Total G}
    (p : sheet g r y) : sheet (k * g) r (k • y) := by
  obtain ⟨n,a,x,rfl⟩ := cells y
  change lead a g r x at p
  change lead (fun i => k * a i) (k * g) r x
  obtain ⟨S,hS,h,l⟩ := p
  refine ⟨S,fun i hi => congrArg (k * ·) (hS i hi),h,?_⟩
  simpa only [other, ne_eq, mul_right_inj] using l

omit [Group G] in
lemma sheet_exists (y : Total G) : ∃ (g : G) (r : ℝ), sheet g r y := by
  obtain ⟨n,a,x,rfl⟩ := cells y
  let S := Finset.univ.filter fun i => x.val i ≠ 0
  have hs : S.Nonempty := by
    by_contra h
    have z : ∑ i, x.val i = 0 := Finset.sum_eq_zero fun i hi =>
      Classical.byContradiction fun e => h ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩⟩
    exact one_ne_zero (x.property.2.symm.trans z)
  obtain ⟨i,hi,l⟩ := Finset.exists_min_image S id hs
  have hp := lt_of_le_of_ne (x.property.1 i) (Finset.mem_filter.mp hi).2.symm
  refine ⟨a i,x.val i / 2,?_⟩
  change lead a (a i) _ x
  refine ⟨{i},fun j hj => congrArg a (Set.mem_singleton_iff.mp hj),?_,?_⟩
  · have h : x.val i ≤ mass x {i} := by
      unfold mass
      exact Finset.single_le_sum (fun j _ => x.property.1 j) (by simp)
    exact (half_lt_self hp).trans_le h
  · have z : mass x (other a (a i) {i}) = 0 := by
      unfold mass
      apply Finset.sum_eq_zero
      intro j hj
      obtain ⟨hne,k,hk,hjk⟩ := (Finset.mem_filter.mp hj).2
      have hki : k = i := hk
      subst k
      by_contra e
      exact hne (congrArg a (le_antisymm hjk (l j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))))
    rw [z]
    exact half_pos hp

theorem cover (G : Type) [Group G] : IsQuotientCoveringMap (proj G) G where
  toIsQuotientMap := proj_quotient
  continuous_const_smul g := (translate g).continuous
  apply_eq_iff_mem_orbit := proj_fiber
  disjoint := by
    intro y
    obtain ⟨g,r,h⟩ := sheet_exists y
    refine ⟨{z | sheet g r z}, (continuous_Prop.mp (sheet g r).continuous).mem_nhds h, ?_⟩
    rintro k ⟨_,⟨z,hz,rfl⟩,hz'⟩
    change sheet g r z at hz
    change sheet g r (k • z) at hz'
    exact mul_right_cancel ((sheet_unique (sheet_mul k hz) hz').trans (one_mul g).symm)

/-! Contraction by prepending one letter. We descend into the space of paths
before evaluating, so no product of two quotient maps is required. -/

abbrev nextDim (n : SimplexCategory) := ⦋n.len + 1⦌

def weights (n : SimplexCategory) (x : D n) (t : I) : D (nextDim n) :=
  ⟨Fin.cons (t : ℝ) (fun i => (1 - (t : ℝ)) * x.val i), by
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simpa using t.property.1
      | succ j => simpa using mul_nonneg (sub_nonneg.mpr t.property.2) (x.property.1 j)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, x.property.2]
      ring⟩

lemma weights_cont (n : SimplexCategory) :
    Continuous (fun p : D n × I => weights n p.1 p.2) := by
  unfold weights
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    fun_prop
  | succ j =>
    simp only [Fin.cons_succ]
    have h1 : Continuous fun a : D n × I => (1 - (a.2 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun a : D n × I => ((a.1 : Ix n → ℝ) j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    exact h1.mul h2

def extendMap (f : m ⟶ n) : nextDim m ⟶ nextDim n :=
  SimplexCategory.Hom.mk ⟨Fin.cons 0 (fun i => (f i).succ), by
    intro i j h
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_succ, Fin.cons_zero] at h ⊢
        exact absurd h (not_le.mpr (Fin.succ_pos i))
      | succ j =>
        simp only [Fin.cons_succ, Fin.succ_le_succ_iff] at h ⊢
        exact f.toOrderHom.monotone h⟩

lemma weights_nat (f : m ⟶ n) (x : D m) (t : I) :
    stdSimplex.map (extendMap f) (weights m x t) = weights n (stdSimplex.map f x) t := by
  have e₀ : extendMap f 0 = 0 := rfl
  have e₁ (i : Ix m) : extendMap f i.succ = (f i).succ := rfl
  apply Subtype.ext
  funext j
  change (FunOnFinite.linearMap ℝ ℝ (extendMap f) (weights m x t).val) j =
    (Fin.cons (α := fun _ : Ix (nextDim n) => ℝ) (t : ℝ)
      (fun i => (1 - (t : ℝ)) * (FunOnFinite.linearMap ℝ ℝ f x.val) i)) j
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero => simp [e₀,e₁,weights]
  | succ j =>
    simp [e₀,e₁,weights,FunOnFinite.linearMap_apply_apply,Finset.sum_filter,
      Finset.mul_sum,mul_ite]
    intro h
    exact (Fin.succ_ne_zero j h.symm).elim

def dropHead (n : SimplexCategory) : n ⟶ nextDim n :=
  SimplexCategory.Hom.mk ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

lemma weights_zero (x : D n) :
    weights n x 0 = stdSimplex.map (dropHead n) x := by
  apply Subtype.ext
  funext i
  change _ = (FunOnFinite.linearMap ℝ ℝ (dropHead n) x.val) i
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  have e (j : Ix n) : dropHead n j = j.succ := rfl
  cases i using Fin.cases <;> simp [weights,e]

lemma weights_one (x : D n) :
    weights n x 1 = stdSimplex.vertex 0 := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases <;> simp [weights]

def prepend (n : SimplexCategory) (a : Ix n → G) : C(D n × I, Total G) :=
  ⟨fun p => cell (nextDim n) (Fin.cons 1 a) (weights n p.1 p.2),
    (contCell _ _).comp (weights_cont n)⟩

lemma prepend_nat (f : m ⟶ n) (a : Ix n → G) (x : D m) :
    (prepend m (a ∘ f)).curry x = (prepend n a).curry (stdSimplex.map f x) := by
  apply ContinuousMap.ext
  intro t
  change cell (nextDim m) (Fin.cons 1 (a ∘ f)) (weights m x t) =
    cell (nextDim n) (Fin.cons 1 a) (weights n (stdSimplex.map f x) t)
  rw [← weights_nat, ← along]
  have e : Fin.cons (1 : G) (a ∘ f) = (Fin.cons 1 a) ∘ (extendMap f) := by
    funext i
    have e₀ : extendMap f 0 = 0 := rfl
    have e₁ (j : Ix m) : extendMap f j.succ = (f j).succ := rfl
    cases i using Fin.cases <;> simp [e₀,e₁]
  rw [e]

def paths (G : Type) [Group G] : C(Total G, C(I, Total G)) :=
  descend (fun n a => (prepend n a).curry) (fun f a x => prepend_nat f a x)
    (fun _ _ => ContinuousMap.continuous _)

def origin (G : Type) [Group G] : Total G :=
  cell ⦋0⦌ (fun _ => 1) (stdSimplex.vertex 0)

lemma paths_zero (y : Total G) : paths G y 0 = y := by
  obtain ⟨n,a,x,rfl⟩ := cells y
  change cell (nextDim n) (Fin.cons 1 a) (weights n x 0) = _
  rw [weights_zero, ← along]
  have e : (Fin.cons (1 : G) a) ∘ (dropHead n) = a := by
    funext i
    exact Fin.cons_succ ..
  rw [e]

lemma paths_one (y : Total G) : paths G y 1 = origin G := by
  obtain ⟨n,a,x,rfl⟩ := cells y
  change cell (nextDim n) (Fin.cons 1 a) (weights n x 1) = _
  rw [weights_one]
  let f : ⦋0⦌ ⟶ nextDim n := SimplexCategory.const _ _ 0
  have e : stdSimplex.map f (stdSimplex.vertex (S := ℝ) 0) = stdSimplex.vertex 0 :=
    stdSimplex.map_vertex f 0
  rw [← e, ← along]
  have h : (Fin.cons (1 : G) a) ∘ f = (fun _ => 1) := by
    funext i
    exact Fin.cons_zero ..
  exact congrArg (fun b => cell ⦋0⦌ b (stdSimplex.vertex 0)) h

theorem contraction (G : Type) [Group G] :
    (ContinuousMap.id (Total G)).Homotopic (ContinuousMap.const _ (origin G)) :=
  ⟨⟨⟨fun p => paths G p.2 p.1,
      (ContinuousMap.continuous_uncurry_of_continuous (paths G)).comp continuous_swap⟩,
    paths_zero,paths_one⟩⟩

end Realization

section Chains
open CategoryTheory AlgebraicTopology Opposite

lemma square_zero {X : Type} [TopologicalSpace X] {n : ℕ} (z : Chain X (n+2)) :
    boundary (boundary z) = 0 := by
  let A := TopCat.of X
  let Cx := (alternatingFaceMapComplex (ModuleCat ℤ)).obj (TopCat.toSSet.obj A ⋙ ModuleCat.free ℤ)
  let E : ∀ j, Chain X j ≃ₗ[ℤ] Cx.X j := fun j =>
    Finsupp.domLCongr (M:=ℤ) (R:=ℤ) (TopCat.toSSetObjEquiv A (op (SimplexCategory.mk j))).symm
  have e (k : ℕ) (w : Chain X (k+1)) :
      (Cx.d (k+1) k).hom (E (k+1) w) = E k (boundary w) := toComplexBd X k w
  apply (E n).injective
  rw [map_zero, ← e, ← e]
  change (Cx.d (n+2) (n+1) ≫ Cx.d (n+1) n).hom (E (n+2) z) = 0
  rw [Cx.d_comp_d, ModuleCat.hom_zero, LinearMap.zero_apply]

end Chains

/-! Straightening on chains. In degree n the inductive datum is an
equivariant operator B raising degree by one. For two (n+1)-simplices
with the same vertices, their difference after applying 1 - B ∂ is a
cycle. Its projection to a point vanishes, so we can fill it upstairs. -/

variable {G : Type} [Group G] {n : ℕ}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def gen (s : Simplex X n) : Chain X n := Finsupp.single s 1

lemma push_gen (f : C(X,Y)) (s : Simplex X n) : push f (gen s) = gen (f.comp s) := by
  simp [push, gen]

lemma pair_gen (a : Cochain X n) (s : Simplex X n) : pair a (gen s) = a s := by
  simp [pair, gen]

lemma on_generators {M : Type} [AddCommGroup M] (f g : Chain X n →ₗ[ℤ] M)
    (h : ∀ s, f (gen s) = g (gen s)) (z : Chain X n) : f z = g z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => rw [map_add,map_add,i,j]
  | single s r =>
    rw [show Finsupp.single s r = r • gen s by simp [gen], map_smul,map_smul,h]

def verts (s : Simplex X n) (i : Fin (n+1)) : X := s (stdSimplex.vertex i)

lemma verts_rest {m : ℕ} (s : Simplex X n) (f : Fin (m+1) → Fin (n+1)) :
    verts (restrict f s) = verts s ∘ f := by
  funext i
  change s (stdSimplex.map f (stdSimplex.vertex i)) = _
  rw [stdSimplex.map_vertex]
  rfl

lemma faces_equal {M : Type} [AddCommGroup M] (L : Chain X n →ₗ[ℤ] M)
    (h : ∀ s t : Simplex X n, verts s = verts t → L (gen s) = L (gen t))
    (s t : Simplex X (n+1)) (e : verts s = verts t) :
    L (boundary (gen s)) = L (boundary (gen t)) := by
  have fac (u : Simplex X (n+1)) :
      boundary (gen u) = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • gen (restrict i.succAbove u) := by
    simp [gen, boundary, Finsupp.smul_single]
  rw [fac,fac,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : verts (restrict i.succAbove s) = verts (restrict i.succAbove t) := by
    rw [verts_rest, verts_rest, e]
  rw [map_smul,map_smul,h _ _ eq]

def collapse (G : Type) [Group G] : C(Total G, Total G) :=
  ContinuousMap.const _ (origin G)

lemma collapse_translate (g : G) (z : Chain (Total G) n) :
    push (collapse G) (push (translate g) z) = push (collapse G) z := by
  rw [← push_compose]
  rfl

lemma translate_mul (g h : G) : translate (g*h) = (translate g).comp (translate h) :=
  ContinuousMap.ext fun y => mul_smul g h y

lemma translate_cancel (g : G) (z : Chain (Total G) n) :
    push (translate g) (push (translate g⁻¹) z) = z := by
  rw [← push_compose, ← translate_mul, mul_inv_cancel,
    show translate (1 : G) = ContinuousMap.id _ from ContinuousMap.ext (one_smul G),
    push_identity]

lemma fill (z : Chain (Total G) (n+1)) (hz : boundary z = 0)
    (hp : push (collapse G) z = 0) :
    ∃ w : Chain (Total G) (n+2), boundary w = z ∧ push (collapse G) w = 0 := by
  obtain ⟨w,h⟩ := htPush (contraction G) z (show IsCycle z from hz)
  change push (ContinuousMap.id _) z - push (collapse G) z = boundary w at h
  rw [push_identity,hp,sub_zero] at h
  refine ⟨w - push (collapse G) w, ?_, ?_⟩
  · rw [map_sub, ← boundaryPush, ← h, hp, sub_zero]
  · rw [map_sub, ← push_compose]
    exact sub_self _

/-- A choice of coordinates in each fiber, with no continuity requirement. -/
lemma coordinates (G : Type) [Group G] :
    ∃ k : Total G → G, ∀ (g : G) y, k (g • y) = g * k y := by
  choose r hr using (fun x : BG G => proj_surj x)
  have h (y : Total G) : ∃ g : G, g • r (proj G y) = y :=
    proj_fiber.mp (hr (proj G y)).symm
  choose k hk using h
  let : IsCancelSMul G (Total G) := (cover G).isCancelSMul
  refine ⟨k,fun g y => IsCancelSMul.right_cancel _ _ (r (proj G y)) ?_⟩
  have e := hk (g • y)
  rw [proj_smul] at e
  rw [e, mul_smul, hk]

abbrev Operator (G : Type) [Group G] (n : ℕ) :=
  Chain (Total G) n →ₗ[ℤ] Chain (Total G) (n+1)

def adjust (B : Operator G n) : Chain (Total G) (n+1) →ₗ[ℤ] Chain (Total G) (n+1) :=
  LinearMap.id - B.comp boundary

lemma adjust_apply (B : Operator G n) (z : Chain (Total G) (n+1)) :
    adjust B z = z - B (boundary z) := rfl

structure Good (B : Operator G n) : Prop where
  equiv : ∀ (g : G) z, B (push (translate g) z) = push (translate g) (B z)
  reduced : ∀ z, push (collapse G) (B z) = 0
  cycle : ∀ s t : Simplex (Total G) (n+1), verts s = verts t →
    boundary (adjust B (gen s - gen t)) = 0

lemma initial (G : Type) [Group G] : Good (0 : Operator G 0) where
  equiv := by simp
  reduced := by simp
  cycle := by
    intro s t e
    have h : ∀ a b : Simplex (Total G) 0, verts a = verts b →
        gen a = gen b := by
      intro a b eq
      have ab : a = b := by
        apply ContinuousMap.ext
        intro x
        rw [Subsingleton.elim x (stdSimplex.vertex 0)]
        exact congrFun eq 0
      rw [ab]
    have k : boundary (gen s) = boundary (gen t) :=
      faces_equal (LinearMap.id : Chain (Total G) 0 →ₗ[ℤ] Chain (Total G) 0) h s t e
    simp [adjust_apply, k]

variable {B : Operator G n}

lemma Good.natural (hb : Good B) (g : G) (z : Chain (Total G) (n+1)) :
    adjust B (push (translate g) z) = push (translate g) (adjust B z) := by
  rw [adjust_apply, adjust_apply, ← boundaryPush, hb.equiv, map_sub]

lemma Good.primitive (hb : Good B) :
    ∃ F : Simplex (Total G) (n+1) → Chain (Total G) (n+2),
      (∀ s, push (collapse G) (F s) = 0) ∧
      ∀ s t, verts s = verts t → boundary (F s - F t) = adjust B (gen s - gen t) := by
  let V := verts (X := Total G) (n := n+1)
  have rep (u : Set.range V) : ∃ s, V s = u.val := u.property
  choose r hr using rep
  let ref := fun s => r (Set.rangeFactorization V s)
  have same (s) : verts (ref s) = verts s := hr (Set.rangeFactorization V s)
  have aux (s) : push (collapse G) (adjust B (gen s - gen (ref s))) = 0 := by
    rw [adjust_apply, map_sub, hb.reduced, sub_zero, map_sub, push_gen, push_gen]
    exact sub_self _
  choose F hF h0 using fun s => fill _ (hb.cycle s (ref s) (same s).symm) (aux s)
  refine ⟨F,h0,fun s t e => ?_⟩
  have eq : ref s = ref t := congrArg r (Subtype.ext e)
  rw [map_sub,hF,hF,eq,← map_sub]
  exact congrArg (adjust B) (by abel)

lemma Good.equivariantPrimitive (hb : Good B) :
    ∃ F : Simplex (Total G) (n+1) → Chain (Total G) (n+2),
      (∀ g s, F ((translate g).comp s) = push (translate g) (F s)) ∧
      (∀ s, push (collapse G) (F s) = 0) ∧
      ∀ s t, verts s = verts t → boundary (F s - F t) = adjust B (gen s - gen t) := by
  obtain ⟨F,h0,hF⟩ := hb.primitive
  obtain ⟨k,hk⟩ := coordinates G
  let a := fun s : Simplex (Total G) (n+1) => k (verts s 0)
  let T := fun (g : G) (s : Simplex (Total G) (n+1)) =>
    push (translate g) (F ((translate g⁻¹).comp s))
  refine ⟨fun s => T (a s) s, ?_, ?_, ?_⟩
  · intro g s
    have e : a ((translate g).comp s) = g * a s := hk g (verts s 0)
    have l : (translate (g * a s)⁻¹).comp ((translate g).comp s) =
        (translate (a s)⁻¹).comp s := by
      apply ContinuousMap.ext
      intro x
      change (g * a s)⁻¹ • (g • s x) = (a s)⁻¹ • s x
      rw [← mul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    dsimp only [T]
    rw [e, l, translate_mul, push_compose]
  · intro s
    dsimp only [T]
    rw [collapse_translate, h0]
  · intro s t e
    have kst : a s = a t := congrArg k (congrFun e 0)
    have l : verts ((translate (a t)⁻¹).comp s) = verts ((translate (a t)⁻¹).comp t) :=
      funext fun i => congrArg (translate (a t)⁻¹) (congrFun e i)
    dsimp only [T]
    rw [kst, ← map_sub, ← boundaryPush, hF _ _ l, ← push_gen, ← push_gen,
      ← map_sub, hb.natural, translate_cancel]

lemma Good.step (hb : Good B) :
    ∃ P : Operator G (n+1), Good P ∧
      ∀ s t : Simplex (Total G) (n+1), verts s = verts t →
        boundary (P (gen s - gen t)) = adjust B (gen s - gen t) := by
  obtain ⟨F,he,h0,hF⟩ := hb.equivariantPrimitive
  let P : Operator G (n+1) := Finsupp.linearCombination ℤ F
  have pg (s) : P (gen s) = F s := by simp [P,gen]
  have eq (s t) (e : verts s = verts t) :
      boundary (P (gen s - gen t)) = adjust B (gen s - gen t) := by
    rw [map_sub P,pg,pg,hF _ _ e]
  refine ⟨P,⟨?_,?_,?_⟩,eq⟩
  · intro g
    refine on_generators (P.comp (push (translate g))) ((push (translate g)).comp P) ?_
    intro s
    simp only [LinearMap.comp_apply,push_gen,pg,he]
  · refine on_generators ((push (collapse G)).comp P) 0 ?_
    intro s
    simp only [LinearMap.comp_apply,pg,h0,LinearMap.zero_apply]
  · intro s t e
    let L : Chain (Total G) (n+1) →ₗ[ℤ] Chain (Total G) (n+1) :=
      adjust B - boundary.comp P
    have hv (u v : Simplex (Total G) (n+1)) (h : verts u = verts v) :
        L (gen u) = L (gen v) := by
      rw [← sub_eq_zero, ← map_sub]
      change adjust B (gen u - gen v) - boundary (P (gen u - gen v)) = 0
      rw [eq _ _ h,sub_self]
    have hh : L (boundary (gen s - gen t)) = 0 := by
      rw [map_sub,map_sub,faces_equal L hv s t e,sub_self]
    change adjust B (boundary (gen s - gen t)) - boundary (P (boundary (gen s - gen t))) = 0 at hh
    rw [adjust_apply, square_zero, map_zero,sub_zero] at hh
    rw [adjust_apply, map_sub]
    exact hh

lemma operators (G : Type) [Group G] (n : ℕ) : ∃ B : Operator G n, Good B := by
  induction n with
  | zero => exact ⟨0,initial G⟩
  | succ n ih =>
    obtain ⟨B,hb⟩ := ih
    obtain ⟨P,hp,_⟩ := hb.step
    exact ⟨P,hp⟩

/-! Lifting and descent. The only use of edges is to compare the vertices
of two lifts after matching their initial points. -/

lemma liftSimplex (s : Simplex (BG G) n) : ∃ u : Simplex (Total G) n, (proj G).comp u = s := by
  let A := ↥(stdSimplex ℝ (Fin (n+1)))
  let : ContractibleSpace A := (convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace
    ⟨_,(stdSimplex.vertex (S := ℝ) (0 : Fin (n+1))).property⟩
  obtain ⟨x,⟨H⟩⟩ := id_nullhomotopic A
  obtain ⟨y,hy⟩ := proj_surj (s x)
  let p := (cover G).isCoveringMap
  let K : C(I × A, BG G) := s.comp H.symm.toContinuousMap
  let c : C(A, Total G) := ContinuousMap.const _ y
  have h (a : A) : K (0,a) = proj G (c a) := (congrArg s (H.symm.apply_zero a)).trans hy.symm
  let L := p.liftHomotopy K c h
  refine ⟨⟨fun a => L (1,a),L.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  apply ContinuousMap.ext
  intro a
  exact (congrFun (p.liftHomotopy_lifts K c h) (1,a)).trans (congrArg s (H.symm.apply_one a))

lemma matchPoint (s t : Simplex (Total G) n)
    (e : proj G (verts s 0) = proj G (verts t 0)) :
    ∃ g : G, verts ((translate g).comp s) 0 = verts t 0 :=
  proj_fiber.mp e.symm

lemma uniqueLift (s t : Simplex (Total G) n)
    (e : (proj G).comp s = (proj G).comp t)
    (h : verts s 0 = verts t 0) : s = t := by
  have l : proj G ∘ s = proj G ∘ t := funext fun x => DFunLike.congr_fun e x
  exact ContinuousMap.ext (congrFun ((cover G).isCoveringMap.eq_of_comp_eq
    s.continuous t.continuous l (stdSimplex.vertex 0) h))

lemma proj_translate (g : G) (s : Simplex (Total G) n) :
    (proj G).comp ((translate g).comp s) = (proj G).comp s :=
  ContinuousMap.ext fun x => proj_smul g (s x)

lemma lift_orbit (s t : Simplex (Total G) n) (h : (proj G).comp s = (proj G).comp t) :
    ∃ g : G, (translate g).comp s = t := by
  obtain ⟨g,hg⟩ := matchPoint s t (DFunLike.congr_fun h (stdSimplex.vertex 0))
  exact ⟨g,uniqueLift _ _ ((proj_translate g s).trans h) hg⟩

lemma edge_lifts (s t : Simplex (Total G) n)
    (h : ∀ f : Fin 2 → Fin (n+1), restrict f ((proj G).comp s) = restrict f ((proj G).comp t)) :
    ∃ g : G, verts ((translate g).comp s) = verts t := by
  let f := fun i : Fin (n+1) => (![0,i] : Fin 2 → Fin (n+1))
  have e (i) : (proj G).comp (restrict (f i) s) = (proj G).comp (restrict (f i) t) := h (f i)
  have a := congrFun (congrArg verts (e 0)) 0
  change proj G (verts (restrict (f 0) s) 0) = proj G (verts (restrict (f 0) t) 0) at a
  rw [verts_rest,verts_rest] at a
  obtain ⟨g,hg⟩ := matchPoint s t a
  refine ⟨g,funext fun i => ?_⟩
  have l : restrict (f i) ((translate g).comp s) = restrict (f i) t := by
    apply uniqueLift
    · exact (proj_translate g (restrict (f i) s)).trans (e i)
    · rw [verts_rest,verts_rest]
      exact hg
  have u := congrFun (congrArg verts l) 1
  rw [verts_rest,verts_rest] at u
  exact u

lemma descend_pair (hb : Good B) (x : Cochain (BG G) (n+1)) :
    ∃ b : Cochain (BG G) n, ∀ z : Chain (Total G) n,
      pair b (push (proj G) z) = pair x (push (proj G) (B z)) := by
  choose u hu using (fun s : Simplex (BG G) n => liftSimplex s)
  let b : Cochain (BG G) n := fun s => pair x (push (proj G) (B (gen (u s))))
  refine ⟨b, on_generators ((pair b).comp (push (proj G)))
    ((pair x).comp ((push (proj G)).comp B)) ?_⟩
  intro s
  simp only [LinearMap.comp_apply,push_gen,pair_gen]
  obtain ⟨g,hg⟩ := lift_orbit s (u ((proj G).comp s)) (hu _).symm
  unfold b
  rw [← hg, ← push_gen, hb.equiv, ← push_compose,
    show (proj G).comp (translate g) = proj G from ContinuousMap.ext (proj_smul g)]

def corrected (x : Cochain X (n+1)) (b : Cochain X n) : Cochain X (n+1) :=
  fun s => x s - pair b (boundary (gen s))

lemma corrected_pair (x : Cochain X (n+1)) (b : Cochain X n) (z : Chain X (n+1)) :
    pair (corrected x b) z = pair x z - pair b (boundary z) := by
  refine on_generators (pair (corrected x b)) (pair x - (pair b).comp boundary) ?_ z
  intro s
  rw [LinearMap.sub_apply,LinearMap.comp_apply,pair_gen,pair_gen,corrected]

lemma lift_value (x : Cochain (BG G) (n+1)) (b : Cochain (BG G) n)
    (h : ∀ z, pair b (push (proj G) z) = pair x (push (proj G) (B z)))
    (s : Simplex (Total G) (n+1)) :
    corrected x b ((proj G).comp s) = pair x (push (proj G) (adjust B (gen s))) := by
  rw [adjust_apply, map_sub, map_sub, ← h, boundaryPush, push_gen, pair_gen, corrected]

lemma on_vertices (hb : Good B) (x : Cochain (BG G) (n+1)) (hx : IsCocycle x)
    (s t : Simplex (Total G) (n+1)) (e : verts s = verts t) :
    pair x (push (proj G) (adjust B (gen s))) =
      pair x (push (proj G) (adjust B (gen t))) := by
  obtain ⟨P,_,hp⟩ := hb.step
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← map_sub, ← hp _ _ e, boundaryPush]
  exact annihilate hx _

theorem straighten (G : Type) [Group G] (n : ℕ) (x : Cochain (BG G) (n+1))
    (hx : IsCocycle x) :
    ∃ b : Cochain (BG G) n, ∀ s t : Simplex (BG G) (n+1),
      (∀ f : Fin 2 → Fin (n+2), restrict f s = restrict f t) →
        corrected x b s = corrected x b t := by
  obtain ⟨B,hb⟩ := operators G n
  obtain ⟨b,h⟩ := descend_pair hb x
  refine ⟨b,fun s t e => ?_⟩
  obtain ⟨u,rfl⟩ := liftSimplex s
  obtain ⟨v,rfl⟩ := liftSimplex t
  obtain ⟨g,hg⟩ := edge_lifts u v e
  rw [← proj_translate g u,lift_value x b h,lift_value x b h]
  exact on_vertices hb x hx _ _ hg

end NovikovStraightening

open NovikovStraightening

theorem OMA.solution : OMA.R_wp_novikov_conjecture_R1.H1 := by
  intro G _ d _ x hx
  obtain ⟨b,hb⟩ := straighten G d x hx
  refine ⟨corrected x b, ?_, hb, ?_⟩
  · intro s
    rw [corrected_pair, hx s, square_zero, map_zero, sub_zero]
  · intro c hc
    change boundary c = 0 at hc
    rw [corrected_pair, hc, map_zero, sub_zero]

end
