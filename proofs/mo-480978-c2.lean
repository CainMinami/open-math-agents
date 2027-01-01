import OMAStatements.S_mo_480978_c2

open OMA.S_mo_480978_c2
open Set MeasureTheory Function Polynomial

namespace HigherLower
noncomputable section
variable {n : ℕ}

/- 用仿射不等式划分多维区域。每个区域上的函数是实代数数域上的多项式。 -/
inductive Lin : (Deal n → ℝ) → Prop
  | const {r : ℝ} : r ∈ K → Lin (fun _ => r)
  | var (i : Player n) : Lin (fun d => d i)
  | add {f g} : Lin f → Lin g → Lin (fun d => f d + g d)
  | scale {r : ℝ} {f} : r ∈ K → Lin f → Lin (fun d => r * f d)

inductive Pol : (Deal n → ℝ) → Prop
  | lin {f} : Lin f → Pol f
  | add {f g} : Pol f → Pol g → Pol (fun d => f d + g d)
  | mul {f g} : Pol f → Pol g → Pol (fun d => f d * g d)

inductive Piece : (Deal n → ℝ) → Prop
  | leaf {f} : Pol f → Piece f
  | node {l f g} : Lin l → Piece f → Piece g →
      Piece (fun d => if l d < 0 then f d else g d)

variable {f g : Deal n → ℝ}

lemma Lin.sub (hf : Lin f) (hg : Lin g) : Lin (fun d => f d - g d) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (K.neg_mem K.one_mem))

lemma Pol.sub (hf : Pol f) (hg : Pol g) : Pol (fun d => f d - g d) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    hf.add ((Pol.lin (Lin.const (K.neg_mem K.one_mem))).mul hg)

lemma Pol.pow (hf : Pol f) (m : ℕ) : Pol (fun d => f d ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact .lin (.const K.one_mem)
  | succ m ih => simp only [pow_succ]; exact ih.mul hf

lemma Piece.add (hf : Piece f) (hg : Piece g) : Piece (fun d => f d + g d) := by
  induction hf with
  | leaf ha =>
    induction hg with
    | leaf hb => exact .leaf (ha.add hb)
    | node hl _ _ ih ik => simp only [add_ite]; exact .node hl ih ik
  | node hl _ _ ih ik => simp only [ite_add]; exact .node hl ih ik

lemma Piece.neg (hf : Piece f) : Piece (fun d => - f d) := by
  induction hf with
  | leaf ha =>
    apply Piece.leaf
    simpa only [neg_one_mul] using (Pol.lin (.const (K.neg_mem K.one_mem))).mul ha
  | node hl _ _ ih ik => simp only [neg_ite]; exact .node hl ih ik

lemma Piece.sub (hf : Piece f) (hg : Piece g) : Piece (fun d => f d - g d) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- 分离一个坐标，其斜率与其他坐标无关。 -/
lemma Lin.sectionAt (hf : Lin f) (i : Player n) :
    ∃ a : ℝ, a ∈ K ∧ ∃ b, Lin b ∧ ∀ d t, f (update d i t) = a * t + b d := by
  induction hf with
  | @const r hr => exact ⟨0, K.zero_mem, _, .const hr, by simp⟩
  | var j =>
    by_cases h : j = i
    · subst j; exact ⟨1, K.one_mem, _, .const K.zero_mem, by simp⟩
    · exact ⟨0, K.zero_mem, _, .var j, by simp [update_of_ne h]⟩
  | add _ _ ih ik =>
    obtain ⟨a, ha, b, hb, e⟩ := ih
    obtain ⟨u, hu, v, hv, w⟩ := ik
    exact ⟨a + u, K.add_mem ha hu, _, hb.add hv, fun d t => by simp only [e,w]; ring⟩
  | @scale r _ hr _ ih =>
    obtain ⟨a, ha, b, hb, e⟩ := ih
    exact ⟨r * a, K.mul_mem hr ha, _, hb.scale hr, fun d t => by simp only [e]; ring⟩

/-- 按积分变量的幂展开。 -/
inductive Expansion : (Deal n → ℝ → ℝ) → Prop
  | term {p} : Pol p → (m : ℕ) → Expansion (fun d t => p d * t ^ m)
  | add {u v} : Expansion u → Expansion v → Expansion (fun d t => u d t + v d t)

lemma Expansion.mul {u v : Deal n → ℝ → ℝ} (hu : Expansion u) (hv : Expansion v) :
    Expansion (fun d t => u d t * v d t) := by
  induction hu with
  | term hp m =>
    induction hv with
    | term hq k =>
      convert Expansion.term (hp.mul hq) (m + k) using 1
      funext d t
      ring
    | add _ _ ih ik => simp only [mul_add]; exact .add ih ik
  | add _ _ ih ik => simp only [add_mul]; exact .add ih ik

lemma Pol.expand (hf : Pol f) (i : Player n) :
    Expansion (fun d t => f (update d i t)) := by
  induction hf with
  | lin hl =>
    obtain ⟨a, ha, b, hb, e⟩ := hl.sectionAt i
    simp_rw [e]
    simpa only [pow_one, pow_zero, mul_one] using
      (Expansion.term (Pol.lin (Lin.const (n := n) ha)) 1).add
        (.term (.lin hb) 0)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

lemma Expansion.cont {u : Deal n → ℝ → ℝ} (hu : Expansion u) (d : Deal n) :
    Continuous (u d) := by
  induction hu with
  | term hp m => exact continuous_const.mul (continuous_id.pow m)
  | add _ _ ih ik => exact ih.add ik

lemma Expansion.integrate {u : Deal n → ℝ → ℝ} (hu : Expansion u)
    {a b} (ha : Lin a) (hb : Lin b) :
    Pol (fun d => ∫ t in a d..b d, u d t) := by
  induction hu with
  | term hp m =>
    simp only [intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv]
    exact hp.mul ((((Pol.lin hb).pow _).sub ((Pol.lin ha).pow _)).mul
      (.lin (.const (K.inv_mem (K.add_mem (K.natCast_mem m) K.one_mem)))))
  | @add u v hu hv ih ik =>
    convert ih.add ik using 1
    funext d
    exact intervalIntegral.integral_add ((hu.cont d).intervalIntegrable _ _)
      ((hv.cont d).intervalIntegrable _ _)

/-- 允许上下限为任意仿射函数，保留积分方向。 -/
structure Slices (u : Deal n → ℝ → ℝ) : Prop where
  integrable : ∀ d a b, IntervalIntegrable (u d) volume a b
  integrate : ∀ {a b : Deal n → ℝ}, Lin a → Lin b →
    Piece (fun d => ∫ t in a d..b d, u d t)

variable {u v w : Deal n → ℝ → ℝ}

lemma transfer {a b : ℝ} {p q : ℝ → ℝ} (hab : a ≤ b)
    (hp : IntervalIntegrable p volume a b) (h : EqOn p q (Ioo a b)) :
    IntervalIntegrable q volume a b ∧ (∫ t in a..b, q t) = ∫ t in a..b, p t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hp ⊢
  exact ⟨hp.congr_fun h measurableSet_Ioo, intervalIntegral.integral_congr_Ioo_of_le hab h.symm⟩

/-- 以仿射条件的分界点为原点取原函数。分界点本身的取值不影响两段积分。 -/
lemma splice {c : Deal n → ℝ} (hc : Lin c) (hu : Slices u) (hv : Slices v)
    (hl : ∀ d t, t < c d → u d t = w d t) (hr : ∀ d t, c d < t → v d t = w d t) :
    Slices w := by
  have step (d : Deal n) (z : ℝ) :
      IntervalIntegrable (w d) volume (c d) z ∧
      (∫ t in c d..z, w d t) =
        if z - c d < 0 then (∫ t in c d..z, u d t) else (∫ t in c d..z, v d t) := by
    split
    next h =>
      obtain ⟨hi, he⟩ := transfer (q := w d) (sub_neg.mp h).le (hu.integrable d z (c d))
        (fun t ht => hl d t ht.2)
      exact ⟨hi.symm, by rw [intervalIntegral.integral_symm, he,
        intervalIntegral.integral_symm z (c d)]⟩
    next h =>
      exact transfer (q := w d) (sub_nonneg.mp (not_lt.mp h)) (hv.integrable d (c d) z)
        (fun t ht => hr d t ht.1)
  have prim {a} (ha : Lin a) : Piece (fun d => ∫ t in c d..a d, w d t) := by
    convert Piece.node (ha.sub hc) (hu.integrate hc ha) (hv.integrate hc ha) using 1
    exact funext fun d => (step d (a d)).2
  refine ⟨fun d a b => (step d a).1.symm.trans (step d b).1, ?_⟩
  intro a b ha hb
  convert (prim hb).sub (prim ha) using 1
  funext d
  have he := intervalIntegral.integral_add_adjacent_intervals
    (step d (a d)).1 ((step d (a d)).1.symm.trans (step d (b d)).1)
  exact eq_sub_of_add_eq' he

lemma Piece.slices (hf : Piece f) (i : Player n) :
    Slices (fun d t => f (update d i t)) := by
  induction hf with
  | leaf hp =>
    exact ⟨fun d a b => ((hp.expand i).cont d).intervalIntegrable a b,
      fun ha hb => .leaf ((hp.expand i).integrate ha hb)⟩
  | @node l f g hl _ _ ih ik =>
    obtain ⟨a, ha, b, hb, e⟩ := hl.sectionAt i
    by_cases h : a = 0
    · subst a
      simp only [e, zero_mul, zero_add]
      constructor
      · intro d s t
        by_cases h : b d < 0
        · simp only [if_pos h]; exact ih.integrable d s t
        · simp only [if_neg h]; exact ik.integrable d s t
      · intro p q hp hq
        convert Piece.node hb (ih.integrate hp hq) (ik.integrate hp hq) using 1
        funext d
        by_cases h : b d < 0 <;> simp [h]
    let c : Deal n → ℝ := fun d => -a⁻¹ * b d
    have hc : Lin c := hb.scale (K.neg_mem (K.inv_mem ha))
    have ex (d : Deal n) (t : ℝ) : l (update d i t) = a * (t - c d) := by
      rw [e]
      dsimp [c]
      field_simp
      ring
    rcases lt_or_gt_of_ne h with hn | hp
    · apply splice hc ik ih
      · intro d t ht
        simp only [ex, if_neg (not_lt.mpr (mul_pos_of_neg_of_neg hn (sub_neg.mpr ht)).le)]
      · intro d t ht
        simp only [ex, if_pos (mul_neg_of_neg_of_pos hn (sub_pos.mpr ht))]
    · apply splice hc ih ik
      · intro d t ht
        simp only [ex, if_pos (mul_neg_of_pos_of_neg hp (sub_neg.mpr ht))]
      · intro d t ht
        simp only [ex, if_neg (not_lt.mpr (mul_pos hp (sub_pos.mpr ht)).le)]

lemma Piece.average (hf : Piece f) (l : List (Player n)) :
    Piece (OMA.S_mo_480978_c2.average l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih =>
    exact ih ((hf.slices i).integrate (.const K.zero_mem) (.const K.one_mem))

/- 合并断点即可细分一维表。判断多项式的符号时，加入非零多项式的全体实根。 -/
variable {α β γ : Type}

lemma flipCell {s : Finset ℝ} {x y} (h : sameCell s x y) : sameCell s y x :=
  fun t ht => ⟨(h t ht).1.symm, (h t ht).2.symm⟩

lemma tabConst (a : α) : table (fun _ => a) := ⟨∅, by simp, by simp⟩

lemma tabPair {p : ℝ → α} {q : ℝ → β} (hp : table p) (hq : table q) (op : α → β → γ) :
    table (fun x => op (p x) (q x)) := by
  obtain ⟨s,hs,h⟩ := hp
  obtain ⟨t,ht,k⟩ := hq
  refine ⟨s ∪ t, fun r hr => (Finset.mem_union.mp hr).elim (hs r) (ht r), ?_⟩
  intro x y e
  simp only [h x y (fun r hr => e r (Finset.mem_union_left _ hr)),
    k x y (fun r hr => e r (Finset.mem_union_right _ hr))]

lemma tabMap {p : ℝ → α} (hp : table p) (op : α → β) : table (fun x => op (p x)) :=
  tabPair hp (tabConst ()) (fun a _ => op a)

lemma tabBind {p : ℝ → α} {q : α → ℝ → β} (hp : table p) (hq : ∀ a, table (q a)) :
    table (fun x => q (p x) x) := by
  classical
  obtain ⟨s, hs, h⟩ := hp
  let key (x : ℝ) (r : s) := (decide (x < r.val), decide (r.val < x))
  have rep (k : s → Bool × Bool) : ∃ x, ∀ y, key y = k → p y = p x := by
    by_cases he : ∃ y, key y = k
    · obtain ⟨x, hx⟩ := he
      refine ⟨x, fun y hy => h y x ?_⟩
      intro r hr
      have hh := congrFun (hy.trans hx.symm) (⟨r,hr⟩ : s)
      simpa [key] using hh
    · exact ⟨0, fun y hy => (he ⟨y,hy⟩).elim⟩
  choose r hr using rep
  choose t ht et using fun k => hq (p (r k))
  refine ⟨s ∪ Finset.univ.biUnion t, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with e | e
    · exact hs a e
    obtain ⟨k, _, he⟩ := Finset.mem_biUnion.mp e
    exact ht k a he
  · intro x y hxy
    simp only [← h x y (fun a ha => hxy a (Finset.mem_union_left _ ha)), hr (key x) x rfl]
    exact et (key x) x y fun a ha => hxy a (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, ha⟩))

lemma signTable (p : Polynomial K) : table (fun x : ℝ => aeval x p < 0) := by
  classical
  by_cases h : p = 0
  · subst p; simpa using tabConst ((0 : ℝ) < 0)
  let q : Polynomial ℝ := p.map (algebraMap K ℝ)
  have nq : q ≠ 0 := Polynomial.map_ne_zero h
  let s := (Polynomial.finite_setOfPred_isRoot nq).toFinset
  have mem (x : ℝ) : x ∈ s ↔ aeval x p = 0 := by
    simp only [s, Set.Finite.mem_toFinset, mem_ofPred_eq, Polynomial.IsRoot,
      q, eval_map, aeval_def]
  refine ⟨s, ?_, ?_⟩
  · intro t ht
    rw [mem_algebraicClosure_iff]
    by_contra hn
    exact (Transcendental.algebraicClosure hn) ⟨p,h,(mem t).mp ht⟩
  have step (x y : ℝ) (e : sameCell s x y) (hx : aeval x p < 0) : aeval y p < 0 := by
    by_contra! hy
    rcases le_total x y with l | l
    · obtain ⟨z, hz, he⟩ := intermediate_value_Icc l p.continuous_aeval.continuousOn
        (show (0 : ℝ) ∈ Icc (aeval x p) (aeval y p) from ⟨hx.le, hy⟩)
      have hxz : x < z := lt_of_le_of_ne hz.1 (by rintro rfl; exact hx.ne he)
      exact (not_lt.mpr hz.2) ((e z ((mem z).mpr he)).1.mp hxz)
    · obtain ⟨z, hz, he⟩ := intermediate_value_Icc' l p.continuous_aeval.continuousOn
        (show (0 : ℝ) ∈ Icc (aeval x p) (aeval y p) from ⟨hx.le, hy⟩)
      have hzx : z < x := lt_of_le_of_ne hz.2 (by rintro rfl; exact hx.ne he)
      exact (not_lt.mpr hz.1) ((e z ((mem z).mpr he)).2.mp hzx)
  exact fun x y e => propext ⟨step x y e, step y x (flipCell e)⟩

lemma Pol.specialize (hf : Pol f) (i : Player n) :
    ∃ p : Polynomial K, ∀ x : ℝ, f (update (fun _ => 0) i x) = aeval x p := by
  induction hf with
  | lin hl =>
    induction hl with
    | @const r hr =>
      refine ⟨C (⟨r,hr⟩ : K), fun x => ?_⟩
      rw [aeval_C]; rfl
    | var j =>
      by_cases h : j = i
      · subst j; exact ⟨X, by simp⟩
      · exact ⟨0, by simp [update_of_ne h]⟩
    | add _ _ ih ik =>
      obtain ⟨p,e⟩ := ih
      obtain ⟨q,k⟩ := ik
      exact ⟨p + q, by simp [e,k]⟩
    | @scale r _ hr _ ih =>
      obtain ⟨p,e⟩ := ih
      refine ⟨C (⟨r,hr⟩ : K) * p, fun x => ?_⟩
      simp only [map_mul, aeval_C, e]
      rfl
  | add _ _ ih ik =>
    obtain ⟨p,e⟩ := ih
    obtain ⟨q,k⟩ := ik
    exact ⟨p + q, by simp [e,k]⟩
  | mul _ _ ih ik =>
    obtain ⟨p,e⟩ := ih
    obtain ⟨q,k⟩ := ik
    exact ⟨p * q, by simp [e,k]⟩

lemma Piece.formula (hf : Piece f) (i : Player n) :
    formulas (fun x => f (update (fun _ => 0) i x)) := by
  classical
  induction hf with
  | leaf hp =>
    obtain ⟨p, e⟩ := hp.specialize i
    exact ⟨_, tabConst p, e⟩
  | node hl _ _ ih ik =>
    obtain ⟨l, el⟩ := (Pol.lin hl).specialize i
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ik
    refine ⟨_, tabPair (signTable l) (tabPair hp hq Prod.mk)
      (fun c v => if c then v.1 else v.2), fun x => ?_⟩
    simp only [el,ep,eq]
    split <;> rfl

lemma compareTable {a b : ℝ → ℝ} (ha : formulas a) (hb : formulas b) :
    table (fun x => a x < b x) := by
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hb
  have h := tabBind (tabPair hp hq (· - ·)) signTable
  simpa only [map_sub, sub_neg, ep, eq] using h

/- 利用已构造的较短历史的决策表，把公开记录对应的事件写成仿射条件的组合。 -/
open scoped Classical

def Guard (P : Deal n → Prop) : Prop :=
  ∀ ⦃f g⦄, Piece f → Piece g → Piece (fun d => if P d then f d else g d)

variable {P Q R : Deal n → Prop}

lemma fixed (a : Prop) : Guard (n := n) (fun _ => a) := by
  intro f g hf hg
  by_cases h : a
  · simpa [h] using hf
  · simpa [h] using hg

lemma test (hf : Lin f) (hg : Lin g) : Guard (fun d => f d < g d) := by
  intro u v hu hv
  simpa only [sub_neg] using Piece.node (hf.sub hg) hu hv

lemma Guard.branch (hp : Guard P) (hq : Guard Q) (hr : Guard R) :
    Guard (fun d => if P d then Q d else R d) := by
  intro f g hf hg
  convert hp (hq hf hg) (hr hf hg) using 1
  funext d
  by_cases h : P d <;> simp [h]

lemma Guard.conj (hp : Guard P) (hq : Guard Q) : Guard (fun d => P d ∧ Q d) := by
  convert hp.branch hq (fixed False) using 1
  funext d
  by_cases h : P d <;> simp [h]

lemma Guard.neg (hp : Guard P) : Guard (fun d => ¬ P d) := by
  convert hp.branch (fixed False) (fixed True) using 1
  funext d
  by_cases h : P d <;> simp [h]

lemma report (a : Prop) (hp : Guard P) : Guard (fun d => a ↔ P d) := by
  by_cases h : a
  · simpa [h] using hp
  · simpa [h] using hp.neg

lemma guardAll (F : Player n → Deal n → Prop) (h : ∀ j, Guard (F j)) :
    Guard (fun d => ∀ j, F j d) := by
  suffices ∀ s : Finset (Player n), Guard (fun d => ∀ j ∈ s, F j d) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (fixed (n := n) True)
  | @insert j s hj ih => simpa only [Finset.forall_mem_insert] using (h j).conj ih

lemma guardTable {a : ℝ → Bool} (ha : table a) (i : Player n) :
    Guard (fun d => a (d i) = true) := by
  obtain ⟨s, hs, e⟩ := ha
  have extend (t : Finset ℝ) (ht : ∀ r ∈ t, r ∈ K) (U : Set ℝ)
      (h : ∀ x ∈ U, ∀ y ∈ U, sameCell t x y → a x = a y) :
      ∃ P : Deal n → Prop, Guard P ∧ ∀ d, d i ∈ U → (P d ↔ a (d i) = true) := by
    induction t using Finset.induction_on generalizing U with
    | empty =>
      by_cases hU : U.Nonempty
      · obtain ⟨x,hx⟩ := hU
        exact ⟨_, fixed (a x = true), fun d hd => by rw [h x hx (d i) hd (by simp [sameCell])]⟩
      · exact ⟨_, fixed False, fun d hd => (hU ⟨_,hd⟩).elim⟩
    | @insert r t _ ih =>
      have hr : r ∈ K := ht r (Finset.mem_insert_self ..)
      have hk : ∀ z ∈ t, z ∈ K := fun z hz => ht z (Finset.mem_insert_of_mem hz)
      obtain ⟨L, hL, el⟩ := ih hk (U ∩ Iio r) (by
        intro x hx y hy ex
        apply h x hx.1 y hy.1
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨iff_of_true hx.2 hy.2, iff_of_false (not_lt.mpr (le_of_lt hx.2))
            (not_lt.mpr (le_of_lt hy.2))⟩
        · exact ex z hz)
      obtain ⟨G, hG, eg⟩ := ih hk (U ∩ Ioi r) (by
        intro x hx y hy ex
        apply h x hx.1 y hy.1
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨iff_of_false (not_lt.mpr (le_of_lt hx.2)) (not_lt.mpr (le_of_lt hy.2)),
            iff_of_true hx.2 hy.2⟩
        · exact ex z hz)
      refine ⟨_, (test (.var i) (.const hr)).branch hL
        ((test (.const hr) (.var i)).branch hG (fixed (a r = true))), ?_⟩
      intro d hd
      rcases lt_trichotomy (d i) r with l | eq | g
      · simpa [l] using el d ⟨hd,l⟩
      · simp [eq]
      · simpa [g, not_lt.mpr g.le] using eg d ⟨hd,g⟩
  obtain ⟨P,hP,eP⟩ := extend s hs univ (fun x _ y _ => e x y)
  convert hP using 1
  exact funext fun d => propext (eP d (mem_univ _)).symm

lemma guardWin (h : Hist n) (i : Player n) (b : Bool) : Guard (win h i b) := by
  have sumLin (s : Finset (Player n)) : Lin (fun d => ∑ j ∈ s, d j) := by
    induction s using Finset.induction_on with
    | empty => simp; exact .const K.zero_mem
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (Lin.var j).add ih
  let s := (live h).erase i
  have hc := (Lin.var i).scale (K.natCast_mem s.card)
  cases b
  · exact test hc (sumLin s)
  · exact test (sumLin s) hc

lemma guardNext {a : Player n → ℝ → Bool} (ha : ∀ i, table (a i)) (h : Hist n)
    (r : Finset (Player n) × Finset (Player n)) (hp : Guard P) :
    Guard (fun d => P d ∧ ∀ i : Player n,
      (i ∈ r.1 ↔ i ∈ live h ∧ a i (d i) = true) ∧
      (i ∈ r.2 ↔ i ∈ live h ∧ win h i (a i (d i)) d)) := by
  apply hp.conj
  apply guardAll
  intro i
  have hv := guardTable (ha i) i
  refine (report _ ((fixed _).conj hv)).conj (report _ ((fixed _).conj ?_))
  convert hv.branch (guardWin h i true) (guardWin h i false) using 1
  funext d
  cases e : a i (d i) <;> simp

lemma massFormula (hp : Guard P) (i : Player n) : formulas (mass i P) :=
  ((hp (.leaf (.lin (.const K.one_mem))) (.leaf (.lin (.const K.zero_mem)))).average
    (Finset.univ.erase i).toList).formula i

/- 首轮将每位对手的数值关于 1/2 反射，比较变换前后猜对的区域。 -/
lemma avgReflect (i : Player n) (x : ℝ) (l : List (Player n)) (hi : i ∉ l) (S : Player n → Prop)
    (hf : Piece f) (hg : Piece g)
    (cmp : ∀ d e, d i = x → e i = x → (∀ j, S j → e j = 1 - d j) → f d ≤ g e)
    (d e : Deal n) (hd : d i = x) (he : e i = x)
    (hr : ∀ j, S j → j ∉ l → e j = 1 - d j) :
    average l f d ≤ average l g e := by
  induction l generalizing f g S with
  | nil => exact cmp d e hd he (fun j hj => hr j hj (by simp))
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    refine ih hi.2 (fun k => S k ∧ k ≠ j) ((hf.slices j).integrate (.const K.zero_mem) (.const K.one_mem))
      ((hg.slices j).integrate (.const K.zero_mem) (.const K.one_mem)) ?_ ?_
    · intro p q hp hq h
      let v (t : ℝ) := g (update q j t)
      have hv : IntervalIntegrable (fun t => v (1-t)) volume 0 1 := by
        simpa only [sub_self, sub_zero, v] using
          (((hg.slices j).integrable q 0 1).comp_sub_left 1).symm
      have eq : (∫ t in (0 : ℝ)..1, v (1-t)) = ∫ t in (0 : ℝ)..1, v t := by
        rw [intervalIntegral.integral_comp_sub_left v, sub_self, sub_zero]
      apply le_trans _ eq.le
      apply intervalIntegral.integral_mono_on zero_le_one ((hf.slices j).integrable p 0 1) hv
      intro t _
      apply cmp
      · rwa [update_of_ne hi.1]
      · rwa [update_of_ne hi.1]
      · intro k hk
        by_cases hkj : k = j
        · subst k; simp
        · simpa only [update_of_ne hkj] using h k ⟨hk,hkj⟩
    · intro k hk hkl
      exact hr k hk.1 (by simp [hk.2,hkl])

lemma massTrue (i : Player n) (x : ℝ) : mass i (fun _ => True) x = 1 := by
  have unit (l : List (Player n)) (d : Deal n) : average l (fun _ => 1) d = 1 := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [OMA.S_mo_480978_c2.average, intervalIntegral.integral_const, ih]
  simp [mass, unit]

lemma twoAlg : (2 : ℝ) ∈ K := by simp
lemma halfAlg : (1 / 2 : ℝ) ∈ K := K.div_mem K.one_mem twoAlg

def opening (x : ℝ) : Bool := decide (1 / 2 ≤ x)

lemma openingTable : table opening := by
  refine ⟨{1/2}, by simp, ?_⟩
  intro x y h
  have e := (h (1/2) (by simp)).1
  simp only [opening, ← not_lt, e]

lemma openingCut : cutoff opening := by
  refine ⟨1/2, by constructor <;> norm_num, halfAlg, ?_⟩
  intro x hx
  exact ⟨fun l => decide_eq_false (not_le.mpr l), fun l => decide_eq_true l.le⟩

lemma openingBest (i : Player n) (x : ℝ) (b : Bool) :
    mass i (win [] i b) x ≤ mass i (win [] i (opening x)) x := by
  let s : Finset (Player n) := Finset.univ.erase i
  have cmp (d e : Deal n) (hd : d i = x) (he : e i = x)
      (h : ∀ j, j ≠ i → e j = 1 - d j) (hb : b ≠ opening x) :
      win [] i b d → win [] i (opening x) e := by
    have rel : (∑ j ∈ s, e j) = (s.card : ℝ) - ∑ j ∈ s, d j := by
      calc
        (∑ j ∈ s, e j) = ∑ j ∈ s, (1 - d j) :=
          Finset.sum_congr rfl fun j hj => h j (Finset.mem_erase.mp hj).1
        _ = (s.card : ℝ) - ∑ j ∈ s, d j := by simp [Finset.sum_sub_distrib]
    have hn : 0 ≤ (s.card : ℝ) := by positivity
    by_cases hhalf : 1 / 2 ≤ x
    · have eo : opening x = true := decide_eq_true hhalf
      have eb : b = false := by cases b <;> simp_all only [ne_eq, not_true_eq_false]
      rw [eb, eo]
      change (s.card : ℝ) * d i < ∑ j ∈ s, d j → (∑ j ∈ s, e j) < (s.card : ℝ) * e i
      rw [hd, he, rel]
      intro hw
      linarith [mul_le_mul_of_nonneg_left hhalf hn]
    · have eo : opening x = false := decide_eq_false hhalf
      have eb : b = true := by cases b <;> simp_all only [ne_eq, not_true_eq_false]
      rw [eb, eo]
      change (∑ j ∈ s, d j) < (s.card : ℝ) * d i → (s.card : ℝ) * e i < ∑ j ∈ s, e j
      rw [hd, he, rel]
      intro hw
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hhalf) hn]
  by_cases hb : b = opening x
  · rw [hb]
  have piece (a : Bool) : Piece (fun d => if win [] i a d then (1 : ℝ) else 0) :=
    guardWin [] i a (.leaf (.lin (.const K.one_mem))) (.leaf (.lin (.const K.zero_mem)))
  unfold mass
  refine avgReflect i x s.toList (by simp [s]) (fun j => j ≠ i) (piece b) (piece _) ?_ _ _ (by simp)
    (by simp) ?_
  · intro d e hd he h
    by_cases hw : win [] i b d
    · simp [hw, cmp d e hd he h hb hw]
    · simp only [if_neg hw]; split <;> norm_num
  · intro j hj hj'
    exact (hj' (by simp [s,hj])).elim

/- 取断点两两配对的中点，允许两端相同。这样每个开区间和每个断点都有样本。 -/
def probesBetween (s : Finset ℝ) (l u : ℝ) : Finset ℝ :=
  ((s ×ˢ s).image (fun p => (p.1 + p.2) / 2)).filter (· ∈ Icc l u)

abbrev probes (s : Finset ℝ) := probesBetween s 0 1

lemma probesSpec {s : Finset ℝ} (hs : ∀ t ∈ s, t ∈ K) {x} (hx : x ∈ probes s) :
    x ∈ Icc (0 : ℝ) 1 ∧ x ∈ K := by
  obtain ⟨ha,hx⟩ := Finset.mem_filter.mp hx
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  exact ⟨hx, K.div_mem (K.add_mem (hs a ha) (hs b hb)) twoAlg⟩

lemma sample {s : Finset ℝ} {l u : ℝ} (hz : l ∈ s) (ho : u ∈ s) {x : ℝ} (hx : x ∈ Icc l u) :
    ∃ y ∈ probesBetween s l u, sameCell s x y := by
  obtain ⟨a,ha,ma⟩ := Finset.exists_max_image (s.filter (· ≤ x)) id
    ⟨l,Finset.mem_filter.mpr ⟨hz,hx.1⟩⟩
  obtain ⟨b,hb,mb⟩ := Finset.exists_min_image (s.filter (x ≤ ·)) id
    ⟨u,Finset.mem_filter.mpr ⟨ho,hx.2⟩⟩
  obtain ⟨as',ax⟩ := Finset.mem_filter.mp ha
  obtain ⟨bs,bx⟩ := Finset.mem_filter.mp hb
  have az : l ≤ a := ma l (Finset.mem_filter.mpr ⟨hz,hx.1⟩)
  have bo : b ≤ u := mb u (Finset.mem_filter.mpr ⟨ho,hx.2⟩)
  refine ⟨(a+b)/2, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(a,b), Finset.mem_product.mpr ⟨as',bs⟩, rfl⟩, by constructor <;> linarith⟩, ?_⟩
  intro t ht
  rcases lt_trichotomy t x with h | h | h
  · have ta : t ≤ a := ma t (Finset.mem_filter.mpr ⟨ht,h.le⟩)
    have e : t < (a+b)/2 := by linarith
    exact ⟨iff_of_false (not_lt.mpr h.le) (not_lt.mpr e.le), iff_of_true h e⟩
  · have ta : t ≤ a := ma t (Finset.mem_filter.mpr ⟨ht,h.le⟩)
    have bt : b ≤ t := mb t (Finset.mem_filter.mpr ⟨ht,h.ge⟩)
    have e : (a+b)/2 = x := by linarith
    rw [e]; simp
  · have bt : b ≤ t := mb t (Finset.mem_filter.mpr ⟨ht,h.le⟩)
    have e : (a+b)/2 < t := by linarith
    exact ⟨iff_of_true h e, iff_of_false (not_lt.mpr h.le) (not_lt.mpr e.le)⟩

def clash (H L : ℝ → Prop) : Prop :=
  ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, x ∈ K ∧ y ∈ K ∧ x < y ∧ H x ∧ L y

/-- 取首个严格偏好猜高的区域的左端点。若严格偏好排除单阈值，则保留完整的符号表。 -/
lemma selectMove {H L : ℝ → Prop} (hh : table H) (hl : table L)
    (disj : ∀ x, H x → L x → False) :
    ∃ a : ℝ → Bool, table a ∧ (cutoff a ∨ clash H L) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (H x → a x = true) ∧ (L x → a x = false) := by
  obtain ⟨s, hs, e⟩ := tabPair hh hl Prod.mk
  let t : Finset ℝ := insert 0 (insert 1 s)
  have ht : ∀ r ∈ t, r ∈ K := by
    intro r hr
    simp only [t, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | h
    · exact K.zero_mem
    · exact K.one_mem
    · exact hs _ h
  have hz : (0 : ℝ) ∈ t := by simp [t]
  have ho : (1 : ℝ) ∈ t := by simp [t]
  have eq (x y : ℝ) (he : sameCell t x y) : H x = H y ∧ L x = L y := by
    exact Prod.mk.inj (e x y fun z h => he z (by simp [t,h]))
  let hi := (probes t).filter H
  let lo := (probes t).filter L
  by_cases bad : ∃ x ∈ hi, ∃ y ∈ lo, x < y
  · obtain ⟨x,hx,y,hy,hxy⟩ := bad
    obtain ⟨px,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨py,hy'⟩ := Finset.mem_filter.mp hy
    obtain ⟨ix,kx⟩ := probesSpec ht px
    obtain ⟨iy,ky⟩ := probesSpec ht py
    refine ⟨fun z => decide (H z), tabMap hh (fun c => decide c),
      Or.inr ⟨x,ix,y,iy,kx,ky,hxy,hx',hy'⟩, ?_⟩
    intro z _
    exact ⟨fun h => decide_eq_true h, fun h => decide_eq_false (fun q => disj z q h)⟩
  by_cases ne : hi.Nonempty
  · let z := hi.min' ne
    have zm : z ∈ hi := hi.min'_mem ne
    obtain ⟨zp, zh⟩ := Finset.mem_filter.mp zm
    have zi := (probesSpec ht zp).1
    obtain ⟨r,hr,hrmax⟩ := Finset.exists_max_image (t.filter (· ≤ z)) id
      ⟨0, Finset.mem_filter.mpr ⟨hz,zi.1⟩⟩
    obtain ⟨rt,rz⟩ := Finset.mem_filter.mp hr
    have r0 : 0 ≤ r := hrmax 0 (Finset.mem_filter.mpr ⟨hz,zi.1⟩)
    have r1 := rz.trans zi.2
    have before (x) (hx : x ∈ Icc (0 : ℝ) 1) (xr : x < r) : ¬ H x := by
      intro high
      obtain ⟨y,py,ey⟩ := sample hz ho hx
      have hy : H y := (eq x y ey).1 ▸ high
      have zy : z ≤ y := hi.min'_le y (Finset.mem_filter.mpr ⟨py,hy⟩)
      exact (not_lt.mpr (rz.trans zy)) ((ey r rt).1.mp xr)
    have after (x) (hx : x ∈ Icc (0 : ℝ) 1) (rx : r < x) : ¬ L x := by
      intro low
      obtain ⟨y,py,ey⟩ := sample hz ho hx
      have ly : L y := (eq x y ey).2 ▸ low
      have ry := (ey r rt).2.mp rx
      have yz : y ≤ z := le_of_not_gt fun h =>
        bad ⟨z,zm,y,Finset.mem_filter.mpr ⟨py,ly⟩,h⟩
      have same : sameCell t y z := by
        intro a ha
        rcases le_or_gt a z with h | h
        · have ar : a ≤ r := hrmax a (Finset.mem_filter.mpr ⟨ha,h⟩)
          have ay := ar.trans_lt ry
          have az := ay.trans_le yz
          exact ⟨iff_of_false (not_lt.mpr ay.le) (not_lt.mpr az.le), iff_of_true ay az⟩
        · have ya := yz.trans_lt h
          exact ⟨iff_of_true ya h, iff_of_false (not_lt.mpr ya.le) (not_lt.mpr h.le)⟩
      exact disj z zh ((eq y z same).2 ▸ ly)
    let a (x : ℝ) := decide (r < x ∨ H x)
    refine ⟨a, ⟨t, ht, ?_⟩, Or.inl ⟨r,⟨r0,r1⟩,ht r rt,?_⟩, ?_⟩
    · intro x y h
      simp only [a, (h r rt).2, (eq x y h).1]
    · intro x hx
      exact ⟨fun xr => decide_eq_false (not_or.mpr ⟨not_lt.mpr xr.le, before x hx xr⟩),
        fun rx => decide_eq_true (Or.inl rx)⟩
    · intro x hx
      exact ⟨fun high => decide_eq_true (Or.inr high),
        fun low => decide_eq_false (fun h => h.elim (fun rx => after x hx rx low)
          (fun high => disj x high low))⟩
  · refine ⟨_, tabConst false, Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, K.one_mem, ?_⟩, ?_⟩
    · exact fun x hx => ⟨fun _ => rfl, fun l => (not_lt.mpr hx.2 l).elim⟩
    · intro x hx
      obtain ⟨y,py,ey⟩ := sample hz ho hx
      exact ⟨fun high => (ne ⟨y,Finset.mem_filter.mpr ⟨py,(eq x y ey).1 ▸ high⟩⟩).elim,
        fun _ => rfl⟩

/- 计算历史概率和两个联合概率的分段多项式，只让历史概率为正的数值约束动作。 -/
def score (P : Deal n → Prop) (h : Hist n) (i : Player n) (b : Bool) :=
  mass i (fun d => P d ∧ win h i b d)

def prefers (P : Deal n → Prop) (h : Hist n) (i : Player n) (b : Bool) (x : ℝ) :=
  0 < mass i P x ∧ score P h i (!b) x < score P h i b x

lemma scoreFormula (hp : Guard P) (h : Hist n) (i : Player n) (b : Bool) :
    formulas (score P h i b) :=
  massFormula (hp.conj (guardWin h i b)) i

lemma prefTable (hp : Guard P) (h : Hist n) (i : Player n) (b : Bool) :
    table (prefers P h i b) := by
  have zer : formulas (fun _ => 0) :=
    ⟨_, tabConst (0 : Polynomial K), fun x => (map_zero (aeval x)).symm⟩
  exact tabPair (compareTable zer (massFormula hp i))
    (compareTable (scoreFormula hp h i (!b)) (scoreFormula hp h i b)) And

structure Good (P : Deal n → Prop) (h : Hist n) (i : Player n) (a : ℝ → Bool) : Prop where
  finite : table a
  threshold : cutoff a ∨ clash (prefers P h i true) (prefers P h i false)
  best : ∀ x ∈ Icc (0 : ℝ) 1, 0 < mass i P x → ∀ b, score P h i b x ≤ score P h i (a x) x

lemma solveNode (hp : Guard P) (h : Hist n) (i : Player n) :
    ∃ a, Good P h i a := by
  obtain ⟨a,ha,ht,he⟩ := selectMove (prefTable hp h i true) (prefTable hp h i false)
    (fun _ h1 h2 => (not_lt.mpr h1.2.le) h2.2)
  refine ⟨a,ha,ht,?_⟩
  intro x hx pos b
  by_contra! hbad
  cases ea : a x <;> cases b <;> rw [ea] at hbad
  · exact lt_irrefl _ hbad
  · exact Bool.false_ne_true (ea.symm.trans ((he x hx).1 ⟨pos,hbad⟩))
  · exact (Ne.symm Bool.false_ne_true) (ea.symm.trans ((he x hx).2 ⟨pos,hbad⟩))
  · exact lt_irrefl _ hbad

/-- 所有人使用相同的递归构造。首轮使用显式阈值，此后保留与公开历史一致的区域，包括刚被淘汰者的行动。 -/
abbrev Region (n : ℕ) := {P : Deal n → Prop // Guard P}

def move (p : Region n) (h : Hist n) (i : Player n) : ℝ → Bool :=
  if stalled h then fun _ => decide (i ∈ lastHigher h)
  else if h.length < n then
    if h = [] then opening else (solveNode p.property h i).choose
  else fun _ => false

lemma moveTable (p : Region n) (h : Hist n) (i : Player n) : table (move p h i) := by
  unfold move
  split
  · exact tabConst _
  · split
    · split
      · exact openingTable
      · exact (solveNode p.property h i).choose_spec.finite
    · exact tabConst _

def region : Hist n → Region n
  | [] => ⟨_, fixed True⟩
  | r :: h => ⟨_, guardNext (moveTable (region h) h) h r (region h).property⟩

def policy (n : ℕ) : Policy n := fun h => move (region h) h

lemma region_eq (h : Hist n) : (region h).val = seen (policy n) h := by
  induction h with
  | nil => rfl
  | cons r h ih =>
    funext d
    change ((region h).val d ∧ _) = _
    rw [ih]
    rfl

lemma existsReversal {σ : Policy n} {h : Hist n} {i : Player n}
    (hb : clash (prefers (seen σ h) h i true) (prefers (seen σ h) h i false)) :
    reversal σ h i := by
  obtain ⟨x,hx,y,hy,ax,ay,hxy,⟨px,ex⟩,⟨py,ey⟩⟩ := hb
  exact ⟨x,hx,y,hy,ax,ay,hxy,px,py,(div_lt_div_iff_of_pos_right px).mpr ex,
    (div_lt_div_iff_of_pos_right py).mpr ey⟩

lemma short (h : Hist n) (hs : ¬ stalled h) : (live h).card + h.length ≤ n := by
  induction h with
  | nil => simp [live, Player]
  | cons r h ih =>
    rw [stalled,not_or] at hs
    have lt := not_le.mp hs.1
    have := ih hs.2
    rw [live,List.length_cons]
    omega

lemma repeatMove (h : Hist n) (hs : stalled h) (i : Player n) :
    policy n h i = fun _ => decide (i ∈ lastHigher h) := by
  unfold policy move
  rw [if_pos hs]

/-- 一轮无人淘汰后，每位存活者都知道一个确定能猜对的答案。 -/
lemma repeatWins (h : Hist n) (d : Deal n) (hs : stalled h) (hd : seen (policy n) h d) :
    ∀ i ∈ live h, win h i (decide (i ∈ lastHigher h)) d := by
  induction h with
  | nil => exact (show False from hs).elim
  | cons r h ih =>
    rw [seen] at hd
    have sub : r.2 ⊆ live h := fun i hi => ((hd.2 i).2.mp hi).1
    have eq : r.2 = live h := by
      rcases (show (live h).card ≤ r.2.card ∨ stalled h from hs) with hc | hs'
      · exact Finset.eq_of_subset_of_card_le sub hc
      · apply Finset.Subset.antisymm sub
        intro i hi
        apply (hd.2 i).2.mpr
        rw [repeatMove h hs' i]
        exact ⟨hi, ih hs' hd.1 i hi⟩
    intro i hi
    obtain ⟨hi', hw⟩ := (hd.2 i).2.mp hi
    have act : decide (i ∈ r.1) = policy n h i (d i) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,(hd.2 i).1,and_iff_right hi']
    change win (r :: h) i (decide (i ∈ r.1)) d
    rw [act]
    unfold win
    rw [show live (r :: h) = live h from eq]
    exact hw

lemma massFalse (i : Player n) (x : ℝ) : mass i (fun _ => False) x = 0 := by
  have empty (l : List (Player n)) (d : Deal n) : average l (fun _ => 0) d = 0 := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [OMA.S_mo_480978_c2.average, ih]
  simp [mass, empty]

lemma sure (h : Hist n) (i : Player n) (b : Bool) (hw : ∀ d, P d → win h i b d) :
    Good P h i (fun _ => b) := by
  refine ⟨tabConst b, Or.inl ?_, ?_⟩
  · cases b
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,K.one_mem,
        fun _ hx => ⟨fun _ => rfl, fun l => (not_lt.mpr hx.2 l).elim⟩⟩
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,K.zero_mem,
        fun _ hx => ⟨fun l => (not_lt.mpr hx.1 l).elim, fun _ => rfl⟩⟩
  · intro x _ hx c
    by_cases he : c = b
    · rw [he]
    have hb : (fun d => P d ∧ win h i b d) = P :=
      funext fun d => propext ⟨And.left, fun hd => ⟨hd,hw d hd⟩⟩
    have hc : (fun d => P d ∧ win h i c d) = (fun _ => False) := by
      funext d
      apply propext
      refine iff_false_intro (fun hd => ?_)
      have w := hw d hd.1
      have w' := hd.2
      cases c <;> cases b <;> simp [win] at he w w'
      · exact (not_lt.mpr w.le) w'
      · exact (not_lt.mpr w.le) w'
    unfold score
    rw [hb,hc,massFalse]
    exact hx.le

lemma atRoot (i : Player n) : policy n [] i = opening := by
  have hn := Fin.pos i
  simp [policy,move,stalled,hn]

lemma goodMove (h : Hist n) (i : Player n) (hi : i ∈ live h) :
    Good (seen (policy n) h) h i (policy n h i) := by
  by_cases hs : stalled h
  · rw [repeatMove h hs i]
    exact sure h i _ fun d hd => repeatWins h d hs hd i hi
  have hl : h.length < n := by
    have := short h hs
    have := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  by_cases he : h = []
  · subst h
    rw [atRoot]
    change Good (fun _ => True) [] i opening
    refine ⟨openingTable, Or.inl openingCut, ?_⟩
    intro x _ _ b
    simpa only [score, true_and] using openingBest i x b
  · rw [← region_eq h]
    unfold policy move
    rw [if_neg hs, if_pos hl, if_neg he]
    exact (solveNode (region h).property h i).choose_spec

/-- 无限轮游戏也只需有限行。额外两个外侧样本使查表在单位区间外也与原策略一致。 -/
lemma representatives (s : Finset ℝ) (hs : s.Nonempty) :
    ∃ pts : Finset ℝ, ∀ x, ∃ y ∈ pts, sameCell s x y := by
  let l := s.min' hs
  let u := s.max' hs
  refine ⟨insert (l-1) (insert (u+1) (probesBetween s l u)), fun x => ?_⟩
  by_cases a : x < l
  · refine ⟨l-1,Finset.mem_insert_self .., ?_⟩
    intro r hr
    have b : l ≤ r := s.min'_le r hr
    have c : l - 1 < r := by linarith
    exact ⟨iff_of_true (a.trans_le b) c,
      iff_of_false (not_lt.mpr (a.trans_le b).le) (not_lt.mpr c.le)⟩
  by_cases b : u < x
  · refine ⟨u+1,Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
    intro r hr
    have a : r ≤ u := s.le_max' r hr
    have c : r < u + 1 := by linarith
    exact ⟨iff_of_false (not_lt.mpr (a.trans_lt b).le) (not_lt.mpr c.le),
      iff_of_true (a.trans_lt b) c⟩
  obtain ⟨y,hy,e⟩ := sample (s.min'_mem hs) (s.max'_mem hs)
    (show x ∈ Icc l u from ⟨not_lt.mp a,not_lt.mp b⟩)
  exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy),e⟩

def code (s : Finset ℝ) (x : ℝ) := (s.filter (· < x), s.filter (x < ·))

lemma code_eq (s : Finset ℝ) (x y : ℝ) : code s x = code s y ↔ sameCell s x y := by
  unfold code
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨l,r⟩ t ht
    have a := congrArg (fun z : Finset ℝ => t ∈ z) r
    have b := congrArg (fun z : Finset ℝ => t ∈ z) l
    exact ⟨by simpa [ht] using a,by simpa [ht] using b⟩
  · intro e
    constructor
    · exact Finset.filter_congr fun t ht => (e t ht).2
    · exact Finset.filter_congr fun t ht => (e t ht).1

lemma makeBook (n : ℕ) :
    ∃ B : Book n, (∀ t ∈ B.cuts, t ∈ K) ∧ (∀ row ∈ B.higher, row.1.length < n) ∧
      lookup B = policy n := by
  let histories : Finset (Hist n) := (List.finite_length_lt _ n).toFinset
  have shortHist (h : Hist n) : h ∈ histories ↔ h.length < n := by simp [histories]
  have tables (h : Hist n) (i : Player n) : table (policy n h i) :=
    moveTable (region h) h i
  unfold table at tables
  choose cuts alg eq using tables
  let s := insert (0 : ℝ) (histories.biUnion fun h => Finset.univ.biUnion (cuts h))
  have hs : ∀ t ∈ s, t ∈ K := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact K.zero_mem
    obtain ⟨h, _, hi⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨i, _, ht⟩ := Finset.mem_biUnion.mp hi
    exact alg h i t ht
  have common (h : Hist n) (hh : h.length < n) (i : Player n) (x y : ℝ)
      (hc : sameCell s x y) : policy n h i x = policy n h i y := by
    apply eq h i x y
    intro t ht
    exact hc t (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨h,(shortHist h).mpr hh,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩⟩))
  obtain ⟨pts,hpts⟩ := representatives s ⟨0,Finset.mem_insert_self ..⟩
  let rows := histories.biUnion fun h => Finset.univ.biUnion fun i =>
    (pts.filter fun y => policy n h i y = true).image fun y => (h,i,code s y)
  have entry (h : Hist n) (i : Player n) (c : Finset ℝ × Finset ℝ) :
      (h,i,c) ∈ rows ↔ h.length < n ∧ ∃ y ∈ pts, policy n h i y = true ∧ code s y = c := by
    simp only [rows, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter, Prod.mk.injEq, shortHist]
    constructor
    · rintro ⟨g,hg,j,y,⟨hy,ha⟩,rfl,rfl,e⟩
      exact ⟨hg,y,hy,ha,e⟩
    · rintro ⟨hh,y,hy,ha,e⟩
      exact ⟨h,hh,i,y,⟨hy,ha⟩,rfl,rfl,e⟩
  refine ⟨⟨s,rows⟩, hs, ?_, ?_⟩
  · rintro ⟨h,i,c⟩ hr
    exact ((entry h i c).mp hr).1
  funext h i x
  by_cases st : stalled h
  · rw [repeatMove h st i]
    simp [lookup, st]
  unfold lookup
  rw [if_neg st]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change (h,i,code s x) ∈ rows ↔ policy n h i x = true
  rw [entry]
  constructor
  · rintro ⟨hh,y,_,hy,hc⟩
    exact (common h hh i y x ((code_eq s y x).mp hc)).symm.trans hy
  · intro ha
    have hh : h.length < n := by
      by_contra hn
      simp only [policy,move,if_neg st,if_neg hn] at ha
      contradiction
    obtain ⟨y,hy,hc⟩ := hpts x
    exact ⟨hh,y,hy,(common h hh i x y hc).symm.trans ha,
      ((code_eq s x y).mpr hc).symm⟩

/-- 在断点中寻找所选各格的最小上界，每个候选只需检查有限个样本。 -/
lemma boundAbove {A : ℝ → Prop} (ht : table A) :
    ∃ l ∈ Icc (0 : ℝ) 1, l ∈ K ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (l ≤ t ↔ ∀ x ∈ Icc (0 : ℝ) 1, A x → x ≤ t) := by
  obtain ⟨s,hs,he⟩ := ht
  let v := insert 0 (insert 1 s)
  have hz : (0 : ℝ) ∈ v := by simp [v]
  have ho : (1 : ℝ) ∈ v := by simp [v]
  have hv (r) (hr : r ∈ v) : r ∈ K := by
    simp only [v,Finset.mem_insert] at hr
    rcases hr with rfl | rfl | e
    · exact K.zero_mem
    · exact K.one_mem
    · exact hs _ e
  have agree (x y : ℝ) (h : sameCell v x y) : A x = A y :=
    he x y (fun r hr => h r (by simp [v,hr]))
  let candidates := v.filter fun r => r ∈ Icc (0 : ℝ) 1 ∧
    ∀ x ∈ probes v, A x → x ≤ r
  have ne : candidates.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨ho, ⟨zero_le_one,le_rfl⟩,
      fun _ hx _ => (probesSpec hv hx).1.2⟩⟩
  let l := candidates.min' ne
  have ml : l ∈ candidates := candidates.min'_mem ne
  obtain ⟨lv,li,lh⟩ := Finset.mem_filter.mp ml
  refine ⟨l,li,hv l lv,fun t ht => ⟨?_,?_⟩⟩
  · intro lt x hx ax
    obtain ⟨y,hy,eq⟩ := sample hz ho hx
    have ay : A y := agree x y eq ▸ ax
    have yl := lh y hy ay
    exact le_trans (le_of_not_gt (fun h => (not_lt.mpr yl) ((eq l lv).2.mp h))) lt
  · intro bound
    obtain ⟨r,hr,mr⟩ := Finset.exists_max_image (v.filter (· ≤ t)) id
      ⟨0,Finset.mem_filter.mpr ⟨hz,ht.1⟩⟩
    obtain ⟨rv,rt⟩ := Finset.mem_filter.mp hr
    have rpos : 0 ≤ r := mr 0 (Finset.mem_filter.mpr ⟨hz,ht.1⟩)
    suffices r ∈ candidates from (candidates.min'_le r this).trans rt
    refine Finset.mem_filter.mpr ⟨rv,⟨rpos,rt.trans ht.2⟩,?_⟩
    intro x hx ax
    have xt := bound x (probesSpec hv hx).1 ax
    by_contra! rx
    have to' : t < 1 := by
      by_contra! h
      have or' : 1 ≤ r := mr 1 (Finset.mem_filter.mpr ⟨ho,h⟩)
      exact not_lt.mpr ((xt.trans ht.2).trans or') rx
    obtain ⟨b,hb,mb⟩ := Finset.exists_min_image (v.filter (t < ·)) id
      ⟨1,Finset.mem_filter.mpr ⟨ho,to'⟩⟩
    have tb := (Finset.mem_filter.mp hb).2
    have bo : b ≤ 1 := mb 1 (Finset.mem_filter.mpr ⟨ho,to'⟩)
    let y := (t+b)/2
    have ty : t < y := by dsimp [y]; linarith
    have yb : y < b := by dsimp [y]; linarith
    have same : sameCell v x y := by
      intro a ha
      rcases le_or_gt a t with h | h
      · have ar : a ≤ r := mr a (Finset.mem_filter.mpr ⟨ha,h⟩)
        have u := ar.trans_lt rx
        have w := h.trans_lt ty
        exact ⟨iff_of_false (not_lt.mpr u.le) (not_lt.mpr w.le), iff_of_true u w⟩
      · have ba : b ≤ a := mb a (Finset.mem_filter.mpr ⟨ha,h⟩)
        have u := xt.trans_lt h
        have w := yb.trans_le ba
        exact ⟨iff_of_true u w, iff_of_false (not_lt.mpr u.le) (not_lt.mpr w.le)⟩
    have ay : A y := agree x y same ▸ ax
    exact not_le.mpr ty (bound y ⟨ht.1.trans ty.le, yb.le.trans bo⟩ ay)

lemma boundBelow {A : ℝ → Prop} (ht : table A) :
    ∃ u ∈ Icc (0 : ℝ) 1, u ∈ K ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (t ≤ u ↔ ∀ x ∈ Icc (0 : ℝ) 1, A x → t ≤ x) := by
  have flip (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 1-x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hr : table (fun x => A (1-x)) := by
    obtain ⟨s,hs,e⟩ := ht
    refine ⟨s.image (fun t => 1-t), ?_, ?_⟩
    · intro r h
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      exact K.sub_mem K.one_mem (hs t ht)
    intro x y h
    apply e
    intro t ht
    obtain ⟨a,b⟩ := h (1-t) (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
    constructor <;> constructor <;> intro w
    · have := b.mp (by linarith); linarith
    · have := b.mpr (by linarith); linarith
    · have := a.mp (by linarith); linarith
    · have := a.mpr (by linarith); linarith
  obtain ⟨l,hl,al,el⟩ := boundAbove hr
  refine ⟨1-l,flip l hl,K.sub_mem K.one_mem al,fun t ht => ⟨?_,?_⟩⟩
  · intro h x hx ax
    have w := (el _ (flip t ht)).mp (by linarith) _ (flip x hx)
      (by simpa only [sub_sub_cancel] using ax)
    linarith
  · intro h
    have w : l ≤ 1-t := by
      apply (el _ (flip t ht)).mpr
      intro x hx ax
      have := h _ (flip x hx) ax
      linarith
    linarith

lemma allCuts {σ : Policy n} {h : Hist n} {i : Player n}
    (hp : Guard (seen σ h)) (hg : Good (seen σ h) h i (σ h i)) : optimalCutoffs σ h i := by
  obtain ⟨l,hl,kl,el⟩ := boundAbove (prefTable hp h i false)
  obtain ⟨u,hu,ku,eu⟩ := boundBelow (prefTable hp h i true)
  have strict (x : ℝ) (b : Bool) :
      x ∈ strictTypes σ h i b ↔ x ∈ Icc (0 : ℝ) 1 ∧ prefers (seen σ h) h i b x := by
    constructor
    · rintro ⟨hx,pos,cmp⟩
      exact ⟨hx,pos,(div_lt_div_iff_of_pos_right pos).mp cmp⟩
    · rintro ⟨hx,pos,cmp⟩
      exact ⟨hx,pos,(div_lt_div_iff_of_pos_right pos).mpr cmp⟩
  have left : IsLUB (insert 0 (strictTypes σ h i false)) l := by
    constructor
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | h
      · exact hl.1
      obtain ⟨ix,px⟩ := (strict x false).mp h
      exact (el l hl).mp le_rfl x ix px
    · intro t ht
      have tz : 0 ≤ t := ht (Set.mem_insert _ _)
      rcases le_total 1 t with h | h
      · exact hl.2.trans h
      apply (el t ⟨tz,h⟩).mpr
      intro x hx px
      exact ht (Set.mem_insert_of_mem _ ((strict x false).mpr ⟨hx,px⟩))
  have right : IsGLB (insert 1 (strictTypes σ h i true)) u := by
    constructor
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | h
      · exact hu.2
      obtain ⟨ix,px⟩ := (strict x true).mp h
      exact (eu u hu).mp le_rfl x ix px
    · intro t ht
      have to' : t ≤ 1 := ht (Set.mem_insert _ _)
      rcases le_total t 0 with h | h
      · exact h.trans hu.1
      apply (eu t ⟨h,to'⟩).mpr
      intro x hx px
      exact ht (Set.mem_insert_of_mem _ ((strict x true).mpr ⟨hx,px⟩))
  refine ⟨l,hl,u,hu,kl,ku,left,right,fun t ht => ⟨?_,?_⟩⟩
  · intro ht'
    refine ⟨σ h i t, ?_⟩
    intro x hx pos b
    unfold survival
    apply (div_le_div_iff_of_pos_right pos).mpr
    rcases lt_trichotomy x t with xt | rfl | tx
    · rw [if_pos xt]
      cases b
      · exact le_rfl
      · exact le_of_not_gt fun bad =>
          (not_le.mpr xt) ((eu t ht).mp ht'.2 x hx ⟨pos,bad⟩)
    · simp only [lt_self_iff_false,if_false]
      exact hg.best _ hx pos b
    · rw [if_neg (not_lt.mpr tx.le),if_pos tx]
      cases b
      · exact le_of_not_gt fun bad =>
          (not_le.mpr tx) ((el t ht).mp ht'.1 x hx ⟨pos,bad⟩)
      · exact le_rfl
  · rintro ⟨tie,best⟩
    refine ⟨(el t ht).mpr ?_,(eu t ht).mpr ?_⟩
    · rintro x hx ⟨pos,low⟩
      by_contra! tx
      have hbest := best x hx pos false
      rw [if_neg (not_lt.mpr tx.le),if_pos tx] at hbest
      exact (not_lt.mpr hbest) ((div_lt_div_iff_of_pos_right pos).mpr low)
    · rintro x hx ⟨pos,high⟩
      by_contra! xt
      have hbest := best x hx pos true
      rw [if_pos xt] at hbest
      exact (not_lt.mpr hbest) ((div_lt_div_iff_of_pos_right pos).mpr high)

end
end HigherLower

open HigherLower

theorem OMA.solution : type_of% @OMA.S_mo_480978_c2.main := by
  intro n _
  obtain ⟨B,alg,len,eq⟩ := makeBook n
  refine ⟨B,alg,len,?_⟩
  dsimp only
  rw [eq]
  refine ⟨fun i x => ⟨massTrue i x,congrFun (atRoot i) x⟩, ?_⟩
  intro h i
  have hp : Guard (seen (policy n) h) := by
    rw [← region_eq h]
    exact (region h).property
  refine ⟨moveTable (region h) h i, massFormula hp i, scoreFormula hp h i, ?_⟩
  intro hi _
  have hg := goodMove h i hi
  refine ⟨allCuts hp hg, hg.threshold.imp_right existsReversal, ?_⟩
  intro x hx pos b
  exact (div_le_div_iff_of_pos_right pos).mpr (hg.best x hx pos b)
