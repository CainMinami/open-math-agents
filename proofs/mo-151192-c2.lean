import OMAStatements.S_mo_151192_c2

open Finset
namespace OMA.S_mo_151192_c2

variable {k N s : ℕ} {p q : Profile k}

/- 一个向量可以由单叶树和二元合并得到。先证明递推保留所有极小向量。 -/
inductive Built (k : ℕ) : Profile k → Prop
  | leaf : Built k (tip k)
  | node {p q : Profile k} : Built k p → Built k q → Built k (fork p q)

lemma at_fin (p : Profile k) (i : Fin (k+1)) : countAt p i.val = p.1 i := by
  simp [countAt, Nat.le_of_lt_succ i.isLt]

lemma at_tip {i : ℕ} (hi : i ≤ k) : countAt (tip k) i = 1 := by
  simp [countAt, hi, tip]

lemma at_zero (p q : Profile k) : countAt (fork p q) 0 = 0 := by
  simp [countAt, fork]

lemma at_next {i : ℕ} (hi : i+1 ≤ k) (p q : Profile k) :
    countAt (fork p q) (i+1) = countAt p i + countAt q i := by
  simp [countAt, hi, fork, show i ≤ k by omega]

lemma increasing (hp : Built k p) {i j : ℕ} (h : i ≤ j) (hj : j ≤ k) :
    countAt p i ≤ countAt p j := by
  induction hp generalizing i j with
  | leaf => rw [at_tip (h.trans hj), at_tip hj]
  | node _ _ L R =>
    cases i with
    | zero => rw [at_zero]; exact Nat.zero_le _
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [at_next (h.trans hj), at_next hj]
        exact Nat.add_le_add (L (i := i) (j := j) (by omega) (by omega))
          (R (i := i) (j := j) (by omega) (by omega))

lemma bounds (hp : Built k p) :
    (∀ i ≤ k, countAt p i ≤ 2^i) ∧ p.2 ≤ 2^(k+1) := by
  induction hp with
  | leaf =>
    constructor
    · intro i hi
      rw [at_tip hi]
      exact Nat.succ_le_of_lt (by positivity)
    · change 1 ≤ 2^(k+1)
      exact Nat.succ_le_of_lt (by positivity)
  | @node p q _ _ L R =>
    constructor
    · intro i hi
      cases i with
      | zero => rw [at_zero]; exact Nat.zero_le _
      | succ i =>
        rw [at_next hi, pow_succ, Nat.mul_two]
        exact Nat.add_le_add (L.1 i (by omega)) (R.1 i (by omega))
    · exact max_le (max_le L.2 R.2) (by
        rw [pow_succ, Nat.mul_two]
        exact Nat.add_le_add (L.1 k le_rfl) (R.1 k le_rfl))

def Sound (S : Finset (Profile k)) := ∀ p ∈ S, Built k p

lemma size_bound {S : Finset (Profile k)} (h : Sound S) :
    S.card ≤ (2^(k+1)+1)^(k+2) := by
  let D := range (2^(k+1)+1)
  let B := Fintype.piFinset (fun _ : Fin (k+1) => D) ×ˢ D
  have sub : S ⊆ B := by
    intro p hp
    obtain ⟨f,g⟩ := bounds (h p hp)
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_, mem_range.mpr (by omega)⟩
    intro i
    unfold D; rw [mem_range, ← at_fin]
    exact Nat.lt_succ_of_le ((f i (by omega)).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  calc
    S.card ≤ B.card := card_le_card sub
    _ = _ := by simp [B, D, Fintype.card_piFinset, pow_succ]

lemma expand_sub (S : Finset (Profile k)) : S ⊆ expand S :=
  subset_union_left

lemma expand_sound {S : Finset (Profile k)} (h : Sound S) : Sound (expand S) := by
  intro r hr
  rcases mem_union.mp hr with hr | hr
  · exact h r hr
  obtain ⟨⟨p,q⟩, hm, rfl⟩ := mem_image.mp hr
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  exact .node (h p (mem_filter.mp hp).1) (h q (mem_filter.mp hq).1)

lemma saturated (n : ℕ) (S : Finset (Profile k)) (h : Sound S)
    (hn : (2^(k+1)+1)^(k+2) < n + S.card) :
    S ⊆ closure n S ∧ Sound (closure n S) ∧ expand (closure n S) = closure n S := by
  induction n generalizing S with
  | zero => have := size_bound h; omega
  | succ n ih =>
    rw [closure]
    by_cases he : expand S = S
    · simp [he, h]
    · have sub := expand_sub S
      have lt := card_lt_card (show S ⊂ expand S from
        ⟨sub, fun hs => he (Subset.antisymm hs sub)⟩)
      obtain ⟨a,b⟩ := ih (expand S) (expand_sound h) (by omega)
      simpa only [if_neg he] using And.intro (sub.trans a) b

lemma stable (k : ℕ) :
    tip k ∈ profiles k ∧ Sound (profiles k) ∧ expand (profiles k) = profiles k := by
  have h : Sound {tip k} := by
    intro p hp
    rw [mem_singleton.mp hp]
    exact .leaf
  obtain ⟨a,b⟩ := saturated ((2^(k+1)+1)^(k+2)) _ h (by simp)
  exact ⟨a (mem_singleton_self _), b⟩

lemma smaller {S : Finset (Profile k)} (hp : p ∈ S) :
    ∃ r ∈ frontier S, r ≤ p := by
  obtain ⟨r, hr, hmin⟩ := S.exists_le_minimal hp
  refine ⟨r, mem_filter.mpr ⟨hmin.1, ?_⟩, hr⟩
  intro q hq hqr
  have e : q ≤ r := ⟨hqr.2, hqr.1⟩
  exact le_antisymm e (hmin.2 hq e)

lemma at_mono (h : p ≤ q) (i : ℕ) : countAt p i ≤ countAt q i := by
  unfold countAt
  split
  · exact h.1 _
  · exact le_rfl

lemma fork_mono {p' q' : Profile k} (h : p ≤ p') (g : q ≤ q') :
    fork p q ≤ fork p' q' := by
  constructor
  · intro i
    simp only [fork]
    split
    · exact le_rfl
    · exact Nat.add_le_add (at_mono h _) (at_mono g _)
  · exact max_le_max (max_le_max h.2 g.2) (Nat.add_le_add (at_mono h k) (at_mono g k))

lemma represented (hp : Built k p) : ∃ r ∈ profiles k, r ≤ p := by
  induction hp with
  | leaf => exact ⟨_, (stable k).1, le_rfl⟩
  | node _ _ L R =>
    obtain ⟨_, ha, h⟩ := L
    obtain ⟨_, hb, g⟩ := R
    obtain ⟨a, ha', h'⟩ := smaller ha
    obtain ⟨b, hb', g'⟩ := smaller hb
    refine ⟨fork a b, ?_, fork_mono (h'.trans h) (g'.trans g)⟩
    rw [← (stable k).2.2]
    exact mem_union_right _ (mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha',hb'⟩, rfl⟩)

lemma cost_le (hp : Built k p) (hz : p.1 = 0) :
    ∃ d ∈ costs k, d ≤ p.2 := by
  obtain ⟨r, hr, h⟩ := represented hp
  have e : r.1 = 0 := by
    funext i
    have hi := h.1 i
    rw [hz] at hi
    exact Nat.eq_zero_of_le_zero hi
  exact ⟨r.2, mem_image.mpr ⟨r, mem_filter.mpr ⟨hr,e⟩, rfl⟩, h.2⟩

lemma has_cost (k : ℕ) : (costs k).Nonempty := by
  have trees (n : ℕ) : ∃ p : Profile k, Built k p ∧ ∀ i ≤ k, i < n → countAt p i = 0 := by
    induction n with
    | zero => exact ⟨_, .leaf, by intros; omega⟩
    | succ n ih =>
      obtain ⟨p,hp,h⟩ := ih
      refine ⟨_, .node hp hp, ?_⟩
      intro i hi hn
      cases i with
      | zero => exact at_zero p p
      | succ i => rw [at_next hi, h i (by omega) (by omega), Nat.add_zero]
  obtain ⟨p,hp,h⟩ := trees (k+1)
  have hz : p.1 = 0 := by
    funext i
    rw [← at_fin]
    exact h i (by omega) i.isLt
  obtain ⟨d,hd,_⟩ := cost_le hp hz
  exact ⟨d,hd⟩

lemma optimum (k : ℕ) : answer k = (costs k).min' (has_cost k) - 1 := by
  rw [answer, ← coe_min' (has_cost k), WithTop.untopD_coe]


/- 在逐层扩大的候选集合中，同时为左右两棵子树预留互不相交的名额。 -/
lemma extend_two {D L R : Finset (Fin N)} {m n : ℕ}
    (hL : L ⊆ D) (hR : R ⊆ D) (hd : Disjoint L R)
    (hm : L.card ≤ m) (hn : R.card ≤ n) (hc : m+n ≤ D.card) :
    ∃ U V, L ⊆ U ∧ R ⊆ V ∧ U ⊆ D ∧ V ⊆ D ∧ Disjoint U V ∧
      U.card = m ∧ V.card = n := by
  have sub : L ⊆ D \ R := fun _ hx =>
    mem_sdiff.mpr ⟨hL hx, disjoint_left.mp hd hx⟩
  obtain ⟨U,l,u,cu⟩ := exists_subsuperset_card_eq sub hm
    (by rw [card_sdiff_of_subset hR]; omega)
  have hu : U ⊆ D := fun _ hx => (mem_sdiff.mp (u hx)).1
  have rsub : R ⊆ D \ U := fun _ hx =>
    mem_sdiff.mpr ⟨hR hx, fun hy => (mem_sdiff.mp (u hy)).2 hx⟩
  obtain ⟨V,r,v,cv⟩ := exists_subsuperset_card_eq rsub hn
    (by rw [card_sdiff_of_subset hu]; omega)
  exact ⟨U,V,l,r,hu,fun _ hx => (mem_sdiff.mp (v hx)).1,
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (v hy)).2 hx,cu,cv⟩

def Reserved (F : ℕ → Finset (Fin N)) (p : Profile k) (n : ℕ) (U : Finset (Fin N)) :=
  U ⊆ F n ∧ U.card = countAt p n ∧ ∀ i ≤ n, countAt p i ≤ (U ∩ F i).card

lemma enlarge {F : ℕ → Finset (Fin N)} {n : ℕ} {U V : Finset (Fin N)}
    (hv : V ⊆ F n) (hc : V.card = countAt p n) (hu : U ⊆ V)
    (h : ∀ i < n, countAt p i ≤ (U ∩ F i).card) : Reserved F p n V := by
  refine ⟨hv,hc,?_⟩
  intro i hi
  rcases hi.eq_or_lt with rfl | lt
  · rw [inter_eq_left.mpr hv, hc]
  · exact (h i lt).trans (card_le_card (inter_subset_inter hu (Subset.refl _)))

lemma reserve (hp : Built k p) (hq : Built k q) (F : ℕ → Finset (Fin N))
    (hF : Monotone F) (cap : ∀ i ≤ k, countAt p i + countAt q i ≤ (F i).card)
    (n : ℕ) (hn : n ≤ k) :
    ∃ U V, Disjoint U V ∧ Reserved F p n U ∧ Reserved F q n V := by
  induction n with
  | zero =>
    obtain ⟨U,V,l,r,u,v,d,cu,cv⟩ := extend_two (empty_subset (F 0)) (empty_subset (F 0))
      (by simp) (by simp : (∅ : Finset (Fin N)).card ≤ countAt p 0)
      (by simp : (∅ : Finset (Fin N)).card ≤ countAt q 0) (cap 0 hn)
    exact ⟨U,V,d,enlarge u cu l (by intros; omega),enlarge v cv r (by intros; omega)⟩
  | succ n ih =>
    obtain ⟨L,R,d,⟨hl,cl,pl⟩,⟨hr,cr,pr⟩⟩ := ih (by omega)
    have sub : F n ⊆ F (n+1) := hF (Nat.le_succ n)
    obtain ⟨U,V,l,r,u,v,du,cu,cv⟩ := extend_two (hl.trans sub) (hr.trans sub) d
      (cl.le.trans (increasing hp (Nat.le_succ n) hn))
      (cr.le.trans (increasing hq (Nat.le_succ n) hn)) (cap _ hn)
    exact ⟨U,V,du,enlarge u cu l (fun i hi => pl i (by omega)),
      enlarge v cv r (fun i hi => pr i (by omega))⟩

variable {S : Finset (Fin N)} {a : State N}

def window (t : ℕ) (S : Finset (Fin N)) (a : State N) (i : ℕ) :=
  S.filter fun x => t ≤ a x + i

def Fits (S : Finset (Fin N)) (a : State N) (p : Profile k) :=
  p.2 ≤ S.card ∧ ∀ i ≤ k, countAt p i ≤ (window (k+1) S a i).card

lemma split_cap (h : Fits S a (fork p q)) (i : ℕ) (hi : i ≤ k) :
    countAt p i + countAt q i ≤ (window k S a i).card := by
  rcases hi.eq_or_lt with he | lt
  · subst i
    have e : window k S a k = S := filter_true_of_mem (by intros; omega)
    rw [e]
    exact (max_le_iff.mp h.1).2
  · have e : window (k+1) S a (i+1) = window k S a i := by
      ext x
      simp [window, ← Nat.add_assoc]
    have g := h.2 (i+1) lt
    rw [at_next lt, e] at g
    exact g

lemma branch_fits {U : Finset (Fin N)} {Q : Query N} {b : Bool}
    (hc : p.2 ≤ S.card) (r : Reserved (window k S a) p k U)
    (wrong : ∀ x ∈ U, Q x ≠ b) : Fits S (move k a Q b) p := by
  refine ⟨hc, ?_⟩
  intro i hi
  apply (r.2.2 i hi).trans
  apply card_le_card
  intro x hx
  obtain ⟨u,w⟩ := mem_inter.mp hx
  obtain ⟨hs,hx'⟩ := mem_filter.mp w
  refine mem_filter.mpr ⟨hs, ?_⟩
  simp only [move, if_neg (wrong x u)]
  split <;> omega

lemma make_query (hp : Built k p) (hq : Built k q) (h : Fits S a (fork p q)) :
    ∃ Q, Fits S (move k a Q false) p ∧ Fits S (move k a Q true) q := by
  have mon : Monotone (window k S a) := by
    intro i j hij x hx
    obtain ⟨u,w⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨u, by omega⟩
  obtain ⟨U,V,d,u,v⟩ := reserve hp hq _ mon (split_cap h) k le_rfl
  have hc := max_le_iff.mp (max_le_iff.mp h.1).1
  refine ⟨fun x => decide (x ∈ U), branch_fits hc.1 u ?_, branch_fits hc.2 v ?_⟩
  · intro x hx
    simp [hx]
  · intro x hx
    have hx' : x ∉ U := disjoint_left.mp d.symm hx
    simp [hx']

lemma live_move (a : State N) (Q : Query N) (b : Bool) :
    live k (move k a Q b) ⊆ live k a := by
  intro x hx
  have h := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! he
  simp [move, he] at h
  exact (not_lt.mpr h) he

/- 任意满足名额条件的向量都能迫使 S 至少损失一个候选。
   叶子处接上任意处理较小集合的后续策略。 -/
lemma force_drop (hp : Built k p) (fit : Fits S a p) (sub : live k a ⊆ S)
    (nextWin : ∀ b : State N, live k b ⊂ S → Wins k N s b) : Wins k N s a := by
  induction hp generalizing a with
  | leaf =>
    have h := fit.2 0 (Nat.zero_le _)
    rw [at_tip (Nat.zero_le _)] at h
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨u,v⟩ := mem_filter.mp hx
    apply nextWin a
    refine ⟨sub, fun hs => ?_⟩
    have := (mem_filter.mp (hs u)).2
    omega
  | node hp hq L R =>
    obtain ⟨Q,hl,hr⟩ := make_query hp hq fit
    exact .ask a Q (L hl ((live_move a Q false).trans sub))
      (R hr ((live_move a Q true).trans sub))

lemma upper (h : answer k ≤ s) (a : State N) : Wins k N s a := by
  have aux (S : Finset (Fin N)) : ∀ b : State N, live k b = S → Wins k N s b := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro b hb
      by_cases hs : S.card ≤ s
      · exact .stop b (hb ▸ hs : (live k b).card ≤ s)
      have hm := min'_mem (costs k) (has_cost k)
      obtain ⟨p,hp,he⟩ := mem_image.mp hm
      obtain ⟨mem,hz⟩ := mem_filter.mp hp
      have fit : Fits S b p := by
        constructor
        · rw [optimum] at h
          omega
        · intro i hi
          simp [countAt, hz]
      exact force_drop ((stable k).2.1 p mem) fit hb.subset
        (fun c hc => ih (live k c) hc c rfl)
  exact aux _ a rfl

/- 反向从任意策略提取叶数向量。S 中所有候选尚存时，同一候选
   不可能在两个回答下都增长年龄，故两边的近叶需求必须相加。 -/
lemma combine {Q : Query N} (alive : S ⊆ live k a)
    (hl : Fits S (move k a Q false) p) (hr : Fits S (move k a Q true) q) :
    Fits S a (fork p q) := by
  have cap (i : ℕ) (hi : i ≤ k) :
      countAt p i + countAt q i ≤ (window k S a i).card := by
    let W (b : Bool) := window (k+1) S (move k a Q b) i
    have side (b : Bool) (x : Fin N) (hx : x ∈ W b) :
        x ∈ window k S a i ∧ Q x ≠ b := by
      obtain ⟨u,v⟩ := mem_filter.mp hx
      have ax := (mem_filter.mp (alive u)).2
      simp only [move, if_neg (not_lt.mpr ax)] at v
      split at v
      · omega
      · exact ⟨mem_filter.mpr ⟨u,by omega⟩, by assumption⟩
    have dis : Disjoint (W false) (W true) := by
      apply disjoint_left.mpr
      intro x u v
      have l := (side false x u).2
      have r := (side true x v).2
      cases e : Q x with
      | false => exact l e
      | true => exact r e
    have sub : W false ∪ W true ⊆ window k S a i := by
      intro x hx
      rcases mem_union.mp hx with u | v
      · exact (side _ x u).1
      · exact (side _ x v).1
    have h := card_le_card sub
    rw [card_union_of_disjoint dis] at h
    exact (Nat.add_le_add (hl.2 i hi) (hr.2 i hi)).trans h
  constructor
  · exact max_le (max_le hl.1 hr.1) ((cap k le_rfl).trans (card_filter_le _ _))
  · intro i hi
    cases i with
    | zero => rw [at_zero]; exact Nat.zero_le _
    | succ i =>
      have e : window (k+1) S a (i+1) = window k S a i := by
        ext x
        simp [window, ← Nat.add_assoc]
      rw [at_next hi,e]
      exact cap i (by omega)

lemma extract_profile (hw : Wins k N s a) (hs : s < S.card) :
    ∃ p : Profile k, Built k p ∧ Fits S a p := by
  have finish (b : State N) (h : ¬ S ⊆ live k b) : Fits S b (tip k) := by
    obtain ⟨x,hx,hb⟩ := not_subset.mp h
    simp [live] at hb
    refine ⟨show 1 ≤ S.card by omega, ?_⟩
    intro i hi
    rw [at_tip hi]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
  induction hw with
  | stop a ha =>
    exact ⟨_, .leaf, finish a (fun sub => (not_lt.mpr ((card_le_card sub).trans ha)) hs)⟩
  | ask a Q _ _ L R =>
    by_cases h : S ⊆ live k a
    · obtain ⟨p,hp,fp⟩ := L
      obtain ⟨q,hq,fq⟩ := R
      exact ⟨_, .node hp hq, combine h fp fq⟩
    · exact ⟨_, .leaf, finish a h⟩

lemma lower (hw : Wins k N s 0) (hs : s < N) : answer k ≤ s := by
  obtain ⟨S,_,_,hc⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset (Fin N)))
    (n := s+1) (by simp) (by simpa using hs)
  obtain ⟨p,hp,h⟩ := extract_profile (S := S) hw (by omega)
  have hz : p.1 = 0 := by
    funext i
    have hi : i.val ≤ k := by omega
    have he : window (k+1) S (0 : State N) i.val = ∅ := by
      simp [window, show ¬ k+1 ≤ i.val by omega]
    have g := h.2 i hi
    rw [at_fin, he, card_empty] at g
    exact Nat.eq_zero_of_le_zero g
  obtain ⟨d,hd,hc'⟩ := cost_le hp hz
  have := ((min'_le (costs k) d hd).trans hc').trans h.1
  rw [optimum]
  omega

end OMA.S_mo_151192_c2

open OMA.S_mo_151192_c2

theorem OMA.solution : type_of% @OMA.S_mo_151192_c2.main := by
  intro k N s
  rw [min_le_iff]
  constructor
  · intro hw
    exact or_iff_not_imp_left.mpr fun h => lower hw (lt_of_not_ge h)
  · rintro (hs | hs)
    · exact .stop _ ((card_le_univ _).trans (by simpa using hs))
    · exact upper hs _
