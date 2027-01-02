import OMAStatements.S_mo_366817_c2
open OMA.S_mo_366817_c2 Filter Topology
noncomputable section
namespace ConvexIter
variable {n m : ℕ} {V E : Fin n → Fin m → ℝ} {q p r : Fin m → ℝ}

structure Data (V E : Fin n → Fin m → ℝ) : Prop where
  hm : 0 < m
  v : ∀ i j, 0 ≤ V i j
  vs : ∀ i, ∑ j, V i j = 1
  e : ∀ i j, 0 ≤ E i j
  es : ∀ j, ∑ i, E i j = 1

variable (d : Data V E)
include d

lemma bm (h : q ≤ r) (i) : budget E q i ≤ budget E r i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (d.e i j)

lemma bn (h : 0 ≤ q) (i) : 0 ≤ budget E q i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (d.e i j) (h j)

lemma bs (q : Fin m → ℝ) : ∑ i, budget E q i = ∑ j, q j := by
  unfold budget
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, d.es, one_mul]

lemma support (i : Fin n) : {j | 0 < V i j}.Nonempty := by
  by_contra h
  have hz : ∀ j, V i j = 0 := fun j =>
    le_antisymm (le_of_not_gt fun a => h ⟨j, a⟩) (d.v i j)
  simpa [hz] using d.vs i

omit d in
lemma rl (p : Fin m → ℝ) (i j) (hj : 0 < V i j) :
    ratio V p i ≤ p j / V i j :=
  csInf_le ((Set.toFinite _).bddBelow) ⟨j, hj, rfl⟩

lemma ra (p : Fin m → ℝ) (i) :
    ∃ j, 0 < V i j ∧ ratio V p i = p j / V i j := by
  classical
  obtain ⟨l,hl⟩ := support d i
  let s := Finset.univ.filter fun j => 0 < V i j
  have hs : s.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  obtain ⟨j,hj,h⟩ := Finset.exists_min_image s (fun j => p j / V i j) hs
  have u := (Finset.mem_filter.mp hj).2
  refine ⟨j,u,le_antisymm (rl p i j u) (le_csInf ((support d i).image _) ?_)⟩
  rintro _ ⟨k,hk,rfl⟩
  exact h k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)

lemma rm (h : p ≤ r) (i) : ratio V p i ≤ ratio V r i := by
  obtain ⟨j,hj,e⟩ := ra d r i
  rw [e]
  exact (rl p i j hj).trans (div_le_div_of_nonneg_right (h j) hj.le)

lemma rn (h : 0 ≤ p) (i) : 0 ≤ ratio V p i := by
  obtain ⟨j,hj,e⟩ := ra d p i
  rw [e]
  exact div_nonneg (h j) hj.le

lemma scale (p : Fin m → ℝ) (i) {c : ℝ} (hc : 0 < c) :
    ratio V (c • p) i = c * ratio V p i := by
  obtain ⟨j,hj,e⟩ := ra d p i
  obtain ⟨k,hk,a⟩ := ra d (c • p) i
  apply le_antisymm
  · rw [e, ← mul_div_assoc]
    exact rl _ i j hj
  · rw [a, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (rl p i k hk) hc.le

lemma rc (i : Fin n) : Continuous (fun p => ratio V p i) := by
  classical
  obtain ⟨l,hl⟩ := support d i
  let s := Finset.univ.filter fun j => 0 < V i j
  have hs : s.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  let g := fun j (p : Fin m → ℝ) => p j / V i j
  have eq : (fun p => ratio V p i) = s.inf' hs g := by
    apply le_antisymm
    · exact Finset.le_inf' hs g fun j hj p => rl p i j (Finset.mem_filter.mp hj).2
    · intro p
      obtain ⟨j,hj,e⟩ := ra d p i
      change _ ≤ ratio V p i
      rw [e]
      exact Finset.inf'_le g (show j ∈ s from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩) p
  rw [eq]
  exact Continuous.finset_inf' hs fun j _ => (continuous_apply j).div_const _

lemma normBetter (hq : 0 ≤ q) (hp : Feasible V E q p)
    (a : 0 < ∑ j, q j) (b : (∑ j, p j) ≠ ∑ j, q j) :
    ∃ r, Feasible V E q r ∧ (∑ j, r j) = ∑ j, q j ∧ obj V E q r < obj V E q p := by
  let A := ∑ j, q j
  let B := ∑ j, p j
  have bp : 0 < B := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < budget E q i := by
      by_contra! h
      exact a.not_ge ((bs d q).symm.trans_le (Finset.sum_nonpos fun i _ => h i))
    obtain ⟨j,hj,e⟩ := ra d p i
    have u := hp.2 i hi
    rw [e, lt_div_iff₀ hj, zero_mul] at u
    exact u.trans_le (Finset.single_le_sum (f := p) (fun k _ => hp.1 k) (Finset.mem_univ j))
  let c := A / B
  have cp : 0 < c := div_pos a bp
  have sm : ∑ j, (c • p) j = A := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ bp.ne'
  refine ⟨c • p, ⟨smul_nonneg cp.le hp.1, fun i hi => ?_⟩, sm, ?_⟩
  · rw [scale d p i cp]
    exact mul_pos cp (hp.2 i hi)
  have h (i) : budget E q i * Real.log (ratio V (c • p) i) =
      budget E q i * Real.log c + budget E q i * Real.log (ratio V p i) := by
    rcases (bn d hq i).eq_or_lt with e|e
    · simp [← e]
    rw [scale d p i cp, Real.log_mul cp.ne' (hp.2 i e).ne', mul_add]
  unfold obj
  simp_rw [h]
  rw [sm, Finset.sum_add_distrib, ← Finset.sum_mul, bs d]
  have l := Real.log_lt_sub_one_of_pos (div_pos bp a)
    (show B / A ≠ 1 from fun e => b ((div_eq_one_iff_eq a.ne').mp e))
  rw [show B / A = c⁻¹ by simp [c], Real.log_inv] at l
  have t := mul_lt_mul_of_pos_left l (show 0 < A from a)
  rw [mul_sub, show A * c⁻¹ = B by rw [show c⁻¹ = B / A by simp [c], mul_div_cancel₀ _ a.ne']] at t
  change A - (A * Real.log c + _) < B - _
  linarith

def score (V E : Fin n → Fin m → ℝ) (q p : Fin m → ℝ) :=
  ∏ i, ratio V p i ^ budget E q i

lemma factor (hq : 0 ≤ q) (hp : Feasible V E q p) (i) :
    0 < ratio V p i ^ budget E q i := by
  rcases (bn d hq i).eq_or_lt with h|h
  · simp [← h]
  exact Real.rpow_pos_of_pos (hp.2 i h) _

lemma logScore (hq : 0 ≤ q) (hp : Feasible V E q p) :
    Real.log (score V E q p) = ∑ i, budget E q i * Real.log (ratio V p i) := by
  unfold score
  rw [Real.log_prod (fun i _ => (factor d hq hp i).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (bn d hq i).eq_or_lt with h|h
  · simp [← h]
  exact Real.log_rpow (hp.2 i h) _

lemma uni : uniform m ∈ stdSimplex ℝ (Fin m) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast d.hm.ne'
  refine ⟨fun j => ?_, ?_⟩
  · unfold uniform
    positivity
  simp [uniform, hm]

lemma existsPos (hq : 0 ≤ q) (a : 0 < ∑ j, q j) : ∃ p, Step V E q p := by
  let A := ∑ j, q j
  let K := {p : Fin m → ℝ | 0 ≤ p ∧ ∑ j, p j = A}
  have kc : IsCompact K := by
    have cl : IsClosed K := isClosed_Ici.inter
      (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
    refine (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := fun _ => A)).of_isClosed_subset cl ?_
    intro p hp
    refine ⟨hp.1,fun j => ?_⟩
    exact (Finset.single_le_sum (f := p) (fun k _ => hp.1 k) (Finset.mem_univ j)).trans_eq hp.2
  let u := A • uniform m
  have up (j) : 0 < u j := by
    have hm := d.hm
    change 0 < (∑ j, q j) * (1 / (m : ℝ))
    positivity
  have uk : u ∈ K := by
    refine ⟨fun j => (up j).le, ?_⟩
    simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (uni d).2, mul_one]
  have uf : Feasible V E q u := by
    refine ⟨uk.1, fun i _ => ?_⟩
    obtain ⟨j,hj,e⟩ := ra d u i
    rw [e]
    exact div_pos (up j) hj
  have ct : Continuous (score V E q) :=
    continuous_finsetProd _ fun i _ => (Real.continuous_rpow_const (bn d hq i)).comp (rc d i)
  obtain ⟨p,hp,hmax⟩ := kc.exists_isMaxOn ⟨u,uk⟩ ct.continuousOn
  have sp : 0 < score V E q p :=
    lt_of_lt_of_le (show 0 < score V E q u from Finset.prod_pos fun i _ => factor d hq uf i) (hmax uk)
  have pf : Feasible V E q p := by
    refine ⟨hp.1,fun i hi => (rn d hp.1 i).lt_of_ne fun e => sp.ne' ?_⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← e, Real.zero_rpow hi.ne'])
  have best (r) (hr : Feasible V E q r) (hr' : ∑ j, r j = A) :
      obj V E q p ≤ obj V E q r := by
    have h := Real.log_le_log (show 0 < score V E q r from
      Finset.prod_pos fun i _ => factor d hq hr i) (hmax (show r ∈ K from ⟨hr.1,hr'⟩))
    rw [logScore d hq hr, logScore d hq pf] at h
    unfold obj
    rw [hp.2, hr']
    exact sub_le_sub_left h _
  refine ⟨p,pf,fun r hr => ?_⟩
  by_cases b : ∑ j, r j = A
  · exact best r hr b
  obtain ⟨s,hs,hs',lt⟩ := normBetter d hq hr a b
  exact (best s hs hs').trans lt.le

lemma zeroCase (hq : 0 ≤ q) (a : ¬ 0 < ∑ j, q j) :
    Step V E q 0 ∧ ∀ p, Step V E q p → ∑ j, p j = ∑ j, q j := by
  have z := le_antisymm (le_of_not_gt a) (Finset.sum_nonneg fun j _ => hq j)
  have u (i) : budget E q i = 0 := le_antisymm
    ((Finset.single_le_sum (f := budget E q) (fun k _ => bn d hq k) (Finset.mem_univ i)).trans_eq
      ((bs d q).trans z)) (bn d hq i)
  have f : Feasible V E q 0 := ⟨le_rfl, fun i h => False.elim ((u i).not_gt h)⟩
  constructor
  · refine ⟨f,fun r hr => ?_⟩
    simpa [obj,u] using (show 0 ≤ ∑ j, r j from Finset.sum_nonneg fun j _ => hr.1 j)
  intro p hp
  rw [z]
  exact le_antisymm (by simpa [obj,u] using hp.2 0 f) (Finset.sum_nonneg fun j _ => hp.1.1 j)

lemma mass (hq : 0 ≤ q) (hp : Step V E q p) : ∑ j, p j = ∑ j, q j := by
  by_cases a : 0 < ∑ j, q j
  · by_contra b
    obtain ⟨r,hr,_,lt⟩ := normBetter d hq hp.1 a b
    exact lt.not_ge (hp.2 r hr)
  exact (zeroCase d hq a).2 p hp

lemma meet (p r : Fin m → ℝ) (i) :
    min (ratio V p i) (ratio V r i) ≤ ratio V (p ⊓ r) i := by
  obtain ⟨j,hj,e⟩ := ra d (p ⊓ r) i
  rw [e, Pi.inf_apply]
  rcases le_total (p j) (r j) with h|h
  · rw [inf_eq_left.mpr h]
    exact min_le_of_left_le (rl p i j hj)
  rw [inf_eq_right.mpr h]
  exact min_le_of_right_le (rl r i j hj)

lemma ordered {s : Fin m → ℝ} (hq : 0 ≤ q) (h : q ≤ r)
    (hp : Step V E q p) (hs : Step V E r s) : p ≤ s := by
  have lo : Feasible V E q (p ⊓ s) := by
    refine ⟨le_inf hp.1.1 hs.1.1, fun i hi => ?_⟩
    exact lt_of_lt_of_le (lt_min (hp.1.2 i hi) (hs.1.2 i (hi.trans_le (bm d h i)))) (meet d p s i)
  have hi : Feasible V E r (p ⊔ s) :=
    ⟨hp.1.1.trans le_sup_left,fun i u => (hs.1.2 i u).trans_le (rm d le_sup_right i)⟩
  have row (i) :
      budget E q i * Real.log (ratio V p i) + budget E r i * Real.log (ratio V s i) ≤
      budget E q i * Real.log (ratio V (p ⊓ s) i) +
      budget E r i * Real.log (ratio V (p ⊔ s) i) := by
    have a := bn d hq i
    have b := bm d h i
    have z : budget E r i * Real.log (ratio V s i) ≤
        budget E r i * Real.log (ratio V (p ⊔ s) i) := by
      rcases (a.trans b).eq_or_lt with e|e
      · simp [← e]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (hs.1.2 i e) (rm d le_sup_right i)) e.le
    rcases a.eq_or_lt with e|e
    · simpa [← e] using z
    have u := hp.1.2 i e
    have v := hs.1.2 i (e.trans_le b)
    have w := meet d p s i
    rcases le_total (ratio V p i) (ratio V s i) with k|k
    · rw [min_eq_left k] at w
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log u w) a) z
    rw [min_eq_right k] at w
    have l := mul_le_mul_of_nonneg_left (Real.log_le_log v w) a
    have t := mul_le_mul_of_nonneg_left
      (Real.log_le_log u (rm d (show p ≤ p ⊔ s from le_sup_left) i)) (a.trans b)
    have g := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (Real.log_le_log v k))
    linarith only [l,t,g]
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ => row i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at t
  have sm : (∑ j, (p ⊓ s) j) + (∑ j, (p ⊔ s) j) = (∑ j, p j) + ∑ j, s j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => min_add_max (p j) (s j)
  have opt : Step V E q (p ⊓ s) := by
    refine ⟨lo,fun x hx => le_trans ?_ (hp.2 x hx)⟩
    have w := hs.2 _ hi
    unfold obj at w ⊢
    linarith only [t,sm,w]
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := p ⊓ s) (g := p) (fun j _ => inf_le_left (a := p) (b := s) j)).mp
    ((mass d hq opt).trans (mass d hq hp).symm)
  exact inf_eq_left.mp (funext fun j => eq j (Finset.mem_univ _))

def D (q p : Fin m → ℝ) := ∑ j, |q j - p j|

omit d in
lemma formula (q p : Fin m → ℝ) :
    D q p = (∑ j, q j) + (∑ j, p j) - 2 * ∑ j, (q ⊓ p) j := by
  rw [D, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change |q j - p j| = q j + p j - 2 * min (q j) (p j)
  rcases le_total (q j) (p j) with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  ring

variable {f : (Fin m → ℝ) → (Fin m → ℝ)}
lemma nonexp (hf : ∀ q, 0 ≤ q → Step V E q (f q))
    (hq : 0 ≤ q) (hr : 0 ≤ r) : D (f q) (f r) ≤ D q r := by
  have hu := le_inf hq hr
  have k := hf _ hu
  have w : f (q ⊓ r) ≤ f q ⊓ f r := le_inf
    (ordered d hu inf_le_left k (hf _ hq)) (ordered d hu inf_le_right k (hf _ hr))
  have a := Finset.sum_le_sum (s := Finset.univ) fun j _ => w j
  rw [mass d hu k] at a
  rw [formula, formula, mass d hq (hf _ hq), mass d hr (hf _ hr)]
  linarith only [a]

omit d in
lemma dc (x : Fin m → ℝ) : Continuous (fun y => D y x) :=
  continuous_finsetSum _ fun j _ => ((continuous_apply j).sub continuous_const).abs

omit d in
lemma toD {α : Type} {l : Filter α} {u : α → Fin m → ℝ} {x : Fin m → ℝ}
    (h : Tendsto (fun a => D (u a) x) l (𝓝 0)) : Tendsto u l (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun j => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.eventually (gt_mem_nhds hε)] with a ha
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun k => |u a k - x k|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ j)) ha

omit d in
lemma dz (x : Fin m → ℝ) : D x x = 0 := by simp [D]

lemma cont (hf : ∀ q, 0 ≤ q → Step V E q (f q))
    {S : Set (Fin m → ℝ)} (hs : ∀ y ∈ S, 0 ≤ y) (hq : 0 ≤ q) :
    ContinuousWithinAt f S q := by
  apply toD
  have h : Tendsto (fun y => D y q) (𝓝[S] q) (𝓝 0) := by
    simpa only [dz] using (dc q).continuousWithinAt (s := S) (x := q) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun y => Finset.sum_nonneg fun j _ => abs_nonneg _
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact nonexp d hf (hs y hy) hq

lemma crit (hf : ∀ q, 0 ≤ q → Step V E q (f q))
    (he : ∀ q, 0 ≤ q → ∀ p, Step V E q p ↔ p = f q) :
    (∃ x, f x = x ∧ Tendsto (fun t : ℕ => f^[t] (uniform m)) atTop (𝓝 x)) ↔
      TrappingCriterion V E := by
  let u := fun t : ℕ => f^[t] (uniform m)
  have recu (t) : u (t+1) = f (u t) := Function.iterate_succ_apply' _ _ _
  have us (t) : u t ∈ stdSimplex ℝ (Fin m) := by
    induction t with
    | zero => exact uni d
    | succ t ih =>
      rw [recu]
      have h := hf (u t) ih.1
      exact ⟨h.1.1, (mass d ih.1 h).trans ih.2⟩
  have un (t) : 0 ≤ u t := (us t).1
  constructor
  · rintro ⟨x,hx,ht⟩ K hcl hk h0 inv
    have a (t) : u t ∈ K := by
      induction t with
      | zero => exact h0
      | succ t ih =>
        rw [recu]
        exact inv _ ih _ (hf _ (un t))
    have xk := hcl.mem_of_tendsto ht (Eventually.of_forall a)
    exact ⟨x,xk,(he x (hk xk).1 x).mpr hx.symm⟩
  intro h
  let S := Set.range u
  have sub : S ⊆ stdSimplex ℝ (Fin m) := by
    rintro _ ⟨t,rfl⟩
    exact us t
  have cs := closure_minimal sub (isClosed_stdSimplex ℝ (Fin m))
  have inv : Set.MapsTo f S S := by
    rintro _ ⟨t,rfl⟩
    exact ⟨t+1,recu t⟩
  have tr : ∀ q ∈ closure S, ∀ p, Step V E q p → p ∈ closure S := by
    intro q hq p hp
    have nn : 0 ≤ q := (cs hq).1
    rw [(he _ nn _).mp hp]
    exact (cont d hf (fun y hy => (sub hy).1) nn).mem_closure hq inv
  obtain ⟨x,hx,fix⟩ := h (closure S) isClosed_closure cs (subset_closure ⟨0,rfl⟩) tr
  have xn : 0 ≤ x := (cs hx).1
  have fx := ((he _ xn _).mp fix).symm
  refine ⟨x,fx,toD (u := u) ?_⟩
  have decr : Antitone (fun t => D (u t) x) := by
    apply antitone_nat_of_succ_le
    intro t
    have w := nonexp d hf (un t) xn
    rw [fx, ← recu] at w
    exact w
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have op : IsOpen {y | D y x < ε} := isOpen_lt (dc x) continuous_const
  obtain ⟨_,hy,t,rfl⟩ := mem_closure_iff.mp hx _ op (show D x x < ε by rwa [dz])
  filter_upwards [eventually_ge_atTop t] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ D (u k) x from
    Finset.sum_nonneg fun j _ => abs_nonneg _)]
  exact lt_of_le_of_lt (decr hk) hy

lemma positive (hq : 0 ≤ q) (hp : Step V E q p) (j : Fin m) :
    0 < p j ↔ ∃ i, 0 < budget E q i ∧ 0 < V i j := by
  constructor
  · intro hj
    by_contra h
    let r : Fin m → ℝ := fun k => if k = j then 0 else p k
    have nn : 0 ≤ r := by
      intro k
      change 0 ≤ if k = j then 0 else p k
      split
      · exact le_rfl
      exact hp.1.1 k
    have le : r ≤ p := by
      intro k
      change (if k = j then 0 else p k) ≤ p k
      split
      · exact hp.1.1 k
      exact le_rfl
    have eq (i) (hi : 0 < budget E q i) : ratio V r i = ratio V p i := by
      obtain ⟨k,hk,e⟩ := ra d r i
      have ne : k ≠ j := by
        rintro rfl
        exact h ⟨i,hi,hk⟩
      refine le_antisymm (rm d le i) ?_
      rw [e, show r k = p k from if_neg ne]
      exact rl p i k hk
    have fr : Feasible V E q r := ⟨nn, fun i hi => by rw [eq i hi]; exact hp.1.2 i hi⟩
    have terms (i) : budget E q i * Real.log (ratio V r i) =
        budget E q i * Real.log (ratio V p i) := by
      rcases (bn d hq i).eq_or_lt with a|a
      · simp [← a]
      rw [eq i a]
    have lt : ∑ k, r k < ∑ k, p k := by
      refine Finset.sum_lt_sum (fun k _ => le k) ⟨j,Finset.mem_univ _,?_⟩
      simpa [r] using hj
    have w := hp.2 r fr
    unfold obj at w
    simp_rw [terms] at w
    exact lt.not_ge (sub_le_sub_iff_right _ |>.mp w)
  rintro ⟨i,hi,hij⟩
  have u := (hp.1.2 i hi).trans_le (rl p i j hij)
  rwa [lt_div_iff₀ hij, zero_mul] at u

lemma finiteTest (hf : ∀ q, 0 ≤ q → Step V E q (f q))
    (he : ∀ q, 0 ≤ q → ∀ p, Step V E q p ↔ p = f q) :
    TrappingCriterion V E ↔ SmallSteps V E := by
  constructor
  · intro h ε hε
    obtain ⟨x,_,ht⟩ := (crit d hf he).mpr h
    let u := fun t : ℕ => f^[t] (uniform m)
    have recu (t) : u (t+1) = f (u t) := Function.iterate_succ_apply' _ _ _
    have nn (t) : 0 ≤ u t := by
      induction t with
      | zero => exact (uni d).1
      | succ t ih =>
        rw [recu]
        exact (hf _ ih).1.1
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (ε/2) (half_pos hε)
    refine ⟨N,u,rfl,fun t _ => ?_,?_⟩
    · rw [recu]
      exact hf _ (nn t)
    have a : dist (u N) x < ε/2 := hN N le_rfl
    have b : dist (u (N+1)) x < ε/2 := hN _ (Nat.le_succ N)
    linarith only [a,b,dist_triangle_right (u N) (u (N+1)) x]
  intro h K cl sub init inv
  have nn (y) (hy : y ∈ K) : 0 ≤ y := (sub hy).1
  have ct : ContinuousOn f K := fun y hy => cont d hf nn (nn y hy)
  have kc := (isCompact_stdSimplex ℝ (Fin m)).of_isClosed_subset cl sub
  have residual : ContinuousOn (fun y => dist y (f y)) K := by
    intro y hy
    have a : Tendsto (fun z => z) (𝓝[K] y) (𝓝 y) := nhdsWithin_le_nhds
    have b : Tendsto f (𝓝[K] y) (𝓝 (f y)) := ct y hy
    exact a.dist b
  obtain ⟨x,hx,hmin⟩ := kc.exists_isMinOn ⟨_,init⟩ residual
  refine ⟨x,hx,(he _ (nn _ hx) _).mpr ?_⟩
  by_contra ne
  obtain ⟨N,p,p0,st,lt⟩ := h _ (dist_pos.mpr ne)
  have mem (t) (ht : t ≤ N) : p t ∈ K := by
    induction t with
    | zero => rwa [p0]
    | succ t ih =>
      have le := Nat.le_of_succ_le ht
      exact inv _ (ih le) _ (st t le)
  have k := mem N le_rfl
  rw [(he _ (nn _ k) _).mp (st N le_rfl)] at lt
  exact lt.not_ge (hmin k)

end ConvexIter
open ConvexIter

theorem OMA.solution : type_of% @OMA.S_mo_366817_c2.main := by
  intro n m _ hm V E v vs e es
  have d : Data V E := ⟨hm,v,vs,e,es⟩
  have ex (q : Fin m → ℝ) : ∃ p, 0 ≤ q → Step V E q p := by
    by_cases h : 0 ≤ q
    · by_cases a : 0 < ∑ j, q j
      · obtain ⟨p,hp⟩ := existsPos d h a
        exact ⟨p,fun _ => hp⟩
      exact ⟨0,fun _ => (zeroCase d h a).1⟩
    exact ⟨0, fun u => (h u).elim⟩
  choose f hf using ex
  have he (q) (hq : 0 ≤ q) (p) : Step V E q p ↔ p = f q := by
    constructor
    · intro hp
      exact le_antisymm (ordered d hq le_rfl hp (hf q hq)) (ordered d hq le_rfl (hf q hq) hp)
    rintro rfl
    exact hf q hq
  exact ⟨f, he, fun q h => positive d h (hf q h), fun _ _ h k => nonexp d hf h k,
    crit d hf he, finiteTest d hf he⟩

end
