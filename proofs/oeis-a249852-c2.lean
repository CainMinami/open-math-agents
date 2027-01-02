import OMAStatements.S_oeis_a249852_c2

namespace OMA.S_oeis_a249852_c2

open PowerSeries

private lemma phi_range : 1 < φ ∧ φ < 2 := by
  unfold φ
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor <;> nlinarith [Real.sqrt_nonneg (5:ℝ)]

@[simp] private lemma proj_zero (i : Dir) : project 0 i = 0 := by
  simp [project]

@[simp] private lemma proj_neg (p : Pos) (i : Dir) : project (-p) i = -project p i := by
  simp [project, Finset.sum_neg_distrib]

@[simp] private lemma proj_add (p q : Pos) (i : Dir) :
    project (p + q) i = project p i + project q i := by
  simp [project, add_mul, Finset.sum_add_distrib]

@[simp] private lemma proj_sub (p q : Pos) (i : Dir) :
    project (p - q) i = project p i - project q i := by
  simp [sub_eq_add_neg]

@[simp] private lemma proj_scale (n : ℤ) (p : Pos) (i : Dir) :
    project (n • p) i = n * project p i := by
  simp [project, Finset.mul_sum, mul_assoc]

@[simp] private lemma proj_ray (j i : Dir) :
    project (ray j) i = weight (j - i) := by
  simp [project, ray, ite_mul]

private lemma wt_range (d : Dir) : -φ ≤ weight d ∧ weight d ≤ 2 := by
  unfold weight
  obtain ⟨h, h'⟩ := phi_range
  split_ifs <;> constructor <;> linarith

private lemma offsets (d : Dir) : d = 0 ∨ d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by
  revert d
  decide

private lemma around (i j : Dir) :
    j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := by
  rcases offsets (j - i) with h|h|h|h|h
  · exact .inl (sub_eq_zero.mp h)
  · right; left; rw [sub_eq_iff_eq_add.mp h, add_comm]
  · right; right; left; rw [sub_eq_iff_eq_add.mp h, sub_eq_add_neg, add_comm]
  · right; right; right; left; rw [sub_eq_iff_eq_add.mp h, add_comm]
  · right; right; right; right; rw [sub_eq_iff_eq_add.mp h, sub_eq_add_neg, add_comm]

/- 每轮用两个类型的边表示候选外层。正负系数分别对应两种朝向的步数。
   两类在端点处相接，计数时只保留一份。 -/
private def fan (i : Dir) (m a b : ℤ) : Pos :=
  m • ray i - a • ray (i+1) - b • ray (i-1)

private def shell (m k : ℤ) (p : Pos) : Prop :=
  (∃ i a b, 0 ≤ a ∧ 0 ≤ b ∧ a+b = k ∧ p = fan i m a b) ∨
  (∃ i a b, 0 ≤ a ∧ 0 ≤ b ∧ a+b = m ∧ p = -fan i k a b)

private lemma proj_fan (i : Dir) (m a b : ℤ) :
    project (fan i m a b) i = 2*m + φ * (a+b) := by
  have h₁ : i+1-i = 1 := by abel
  have h₂ : i-1-i = -1 := by abel
  simp only [fan, proj_sub, proj_scale, proj_ray, h₁, h₂, sub_self]
  simp [weight, show (1:Dir) ≠ 0 by decide, show (-1:Dir) ≠ 0 by decide]
  ring

/- 对所有已放置图形同时维护投影界。反向的旧层比最新层多留出至少一个单位，
   足以容纳朝向不同时投影半径的差。 -/
private def bounds (m k : ℤ) (s : Board) : Prop :=
  ∀ w b, (w,b) ∈ s.2 → ∀ i,
    project w i + (if b then 0 else 1) ≤ 2*m + φ*k ∧
    -project w i ≤ φ*m + 2*k

private def valid (m k : ℤ) (s : Board) : Prop :=
  bounds m k s ∧
  (∀ p, p ∈ s.1 ↔ shell m k p) ∧
  (∀ p, p ∈ s.1 → (p,true) ∈ s.2) ∧
  (∀ p, 0 < m → shell k (m-1) p → (-p,false) ∈ s.2)

private lemma next_bounds {m k : ℤ} {s : Board} (hs : valid m k s) :
    bounds (k+1) m (grow s) := by
  intro v b hv i
  rcases hv with ⟨⟨⟨p, hp, j, rfl⟩, _⟩, rfl⟩ | hv
  · obtain ⟨l,u⟩ := hs.1 p true (hs.2.2.1 p hp) i
    obtain ⟨w,w'⟩ := wt_range (j-i)
    simp only [proj_sub, proj_ray, Int.cast_add, Int.cast_one, if_true] at *
    constructor <;> linarith
  · obtain ⟨l,u⟩ := hs.1 (-v) (!b) hv i
    obtain ⟨h,h'⟩ := phi_range
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_true, if_false, proj_neg, Int.cast_add, Int.cast_one] at * <;>
      constructor <;> linarith

private lemma clear_shell {m k : ℤ} {s : Board} (hs : bounds m k s)
    {v : Pos} (h : shell (k+1) m v) : ∀ w b, (w,b) ∈ s.2 → separated v w b := by
  intro w b hw
  obtain ⟨f,g⟩ := phi_range
  rcases h with ⟨i,a,c,_,_,e,rfl⟩ | ⟨i,a,c,_,_,e,rfl⟩
  · refine ⟨i, Or.inl ?_⟩
    have u := (hs w b hw i).2
    rw [proj_fan, ← Int.cast_add, e]
    cases b <;> simp <;> linarith
  · refine ⟨i, Or.inr ?_⟩
    have u := (hs w b hw i).1
    rw [proj_neg, proj_fan, ← Int.cast_add, e]
    cases b <;> simp at u ⊢ <;> linarith

/- 跨过相邻的可用顶点会落入同层另一个五边形中。下面是两种
   镜像情形的中心位移，所有分离轴上的投影绝对值都小于 1。 -/
private lemma tiny (d : Dir) :
    let x := weight (d+2) - weight (d-1) + weight (d+1)
    let y := weight (d-2) - weight (d+1) + weight (d-1)
    (-1 < x ∧ x < 1) ∧ (-1 < y ∧ y < 1) := by
  have hf : (3:ℝ)/2 < φ ∧ φ < 2 := by
    refine ⟨?_, phi_range.2⟩
    unfold φ
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg (5:ℝ)]
  rcases offsets d with rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [weight]
  all_goals repeat' apply And.intro
  all_goals linarith [hf.1, hf.2]

private lemma blocked {v w : Pos} (i : Dir)
    (h : v + w = ray (i+2) - ray (i-1) + ray (i+1) ∨
         v + w = ray (i-2) - ray (i+1) + ray (i-1)) : ¬separated v w true := by
  rintro ⟨j, hj⟩
  rw [← proj_add] at hj
  have t := tiny (i-j)
  have f := phi_range.1
  have h₁ : i+2-j = i-j+2 := by abel
  have h₂ : i-1-j = i-j-1 := by abel
  have h₃ : i+1-j = i-j+1 := by abel
  have h₄ : i-2-j = i-j-2 := by abel
  rcases h with h|h <;> rw [h] at hj <;>
    simp only [proj_add, proj_sub, proj_ray, h₁, h₂, h₃, h₄, if_true] at hj <;>
    rcases hj with hj|hj <;> linarith [t.1.1, t.1.2, t.2.1, t.2.2]

private lemma no_old {m k : ℤ} {s : Board} (hs : valid m k s)
    (hm : 0 < m) {v : Pos} (hv : ∀ w b, (w,b) ∈ s.2 → separated v w b)
    (h : shell k (m-1) v) : False := by
  obtain ⟨i,hi⟩ := hv _ _ (hs.2.2.2 v hm h)
  simp at hi
  rcases hi with hi|hi <;> linarith [phi_range.1]

private lemma no_near {m k : ℤ} {s : Board} (hs : valid m k s)
    {v : Pos} (hv : ∀ w b, (w,b) ∈ s.2 → separated v w b)
    {w : Pos} (hw : shell m k w) (i : Dir)
    (h : v + w = ray (i+2) - ray (i-1) + ray (i+1) ∨
         v + w = ray (i-2) - ray (i+1) + ray (i-1)) : False :=
  blocked i h (hv w true (hs.2.2.1 w ((hs.2.1 w).2 hw)))

private lemma five (i : Dir) :
    i - 1 + 1 = i ∧ i - 1 - 1 = i - 2 ∧ i + 1 + 1 = i + 2 ∧ i + 1 - 1 = i := by
  revert i
  decide

private lemma corners (i : Dir) (m k : ℤ) :
    -fan i k 0 m = fan (i-1) m k 0 ∧ -fan i k m 0 = fan (i+1) m 0 k := by
  obtain ⟨h₁,_,_,h₂⟩ := five i
  simp only [fan, h₁, h₂, zero_smul]
  constructor <;> abel

private lemma canonical {m k : ℤ} {p : Pos} (h : shell m k p) (hk : 0 ≤ k) :
    (∃ i a b, 0 ≤ a ∧ 0 ≤ b ∧ a+b = k ∧ p = fan i m a b) ∨
    (∃ i a b, 0 < a ∧ 0 < b ∧ a+b = m ∧ p = -fan i k a b) := by
  rcases h with h | ⟨i,a,b,ha,hb,e,rfl⟩
  · exact Or.inl h
  by_cases z : a = 0
  · subst a
    rw [zero_add] at e
    subst b
    exact Or.inl ⟨i-1,k,0,hk,le_refl _,add_zero _,(corners i m k).1⟩
  by_cases z' : b = 0
  · subst b
    rw [add_zero] at e
    subst a
    exact Or.inl ⟨i+1,0,k,le_refl _,hk,zero_add _,(corners i m k).2⟩
  exact Or.inr ⟨i,a,b,by omega,by omega,e,rfl⟩

/- 分别检查两类边上的五个顶点。向内的候选要么回到上轮的旧位置，
   要么与本轮的某个邻居相交。 -/
private lemma outerA {m k : ℤ} {s : Board} (hs : valid m k s) (hm : 0 < m)
    (i j : Dir) (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = k)
    (hv : ∀ w c, (w,c) ∈ s.2 → separated (ray j - fan i m a b) w c) :
    shell (k+1) m (ray j - fan i m a b) := by
  rcases around i j with rfl|rfl|rfl|rfl|rfl
  · exfalso
    apply no_old hs hm hv
    refine Or.inr ⟨j,a,b,ha,hb,e,?_⟩
    simp only [fan, sub_smul, one_smul]
    abel
  · refine Or.inr ⟨i,a+1,b,by omega,hb,by omega,?_⟩
    simp only [fan, add_smul, one_smul]
    abel
  · refine Or.inr ⟨i,a,b+1,ha,by omega,by omega,?_⟩
    simp only [fan, add_smul, one_smul]
    abel
  · exfalso
    by_cases ha' : 0 < a
    · apply no_near hs hv (w := fan i m (a-1) (b+1))
        (.inl ⟨i,a-1,b+1,by omega,by omega,by omega,rfl⟩) i
      left
      simp only [fan, sub_smul, add_smul, one_smul]
      abel
    have za : a = 0 := by omega
    subst a
    rw [zero_add] at e
    subst b
    apply no_near hs hv (w := -fan (i-1) k (m-1) 1)
      (.inr ⟨i-1,m-1,1,by omega,by omega,by omega,rfl⟩) (i-1)
    right
    obtain ⟨l,r,_,_⟩ := five i
    have h : i-1-2 = i+2 := by exact (by decide : ∀ t : Dir, t-1-2 = t+2) i
    simp only [fan, l, r, h, sub_smul, zero_smul, one_smul]
    abel
  · exfalso
    by_cases hb' : 0 < b
    · apply no_near hs hv (w := fan i m (a+1) (b-1))
        (.inl ⟨i,a+1,b-1,by omega,by omega,by omega,rfl⟩) i
      right
      simp only [fan, sub_smul, add_smul, one_smul]
      abel
    have zb : b = 0 := by omega
    subst b
    rw [add_zero] at e
    subst a
    apply no_near hs hv (w := -fan (i+1) k 1 (m-1))
      (.inr ⟨i+1,1,m-1,by omega,by omega,by omega,rfl⟩) (i+1)
    left
    obtain ⟨_,_,l,r⟩ := five i
    have h : i+1+2 = i-2 := by exact (by decide : ∀ t : Dir, t+1+2 = t-2) i
    simp only [fan, l, r, h, sub_smul, zero_smul, one_smul]
    abel

private lemma outerB {m k : ℤ} {s : Board} (hs : valid m k s) (hm : 0 < m)
    (i j : Dir) (a b : ℤ) (ha : 0 < a) (hb : 0 < b) (e : a+b = m)
    (hv : ∀ w c, (w,c) ∈ s.2 → separated (ray j - -fan i k a b) w c) :
    shell (k+1) m (ray j - -fan i k a b) := by
  rcases around i j with rfl|rfl|rfl|rfl|rfl
  · refine Or.inl ⟨j,a,b,by omega,by omega,e,?_⟩
    simp only [fan, add_smul, one_smul]
    abel
  · exfalso
    apply no_old hs hm hv
    refine Or.inl ⟨i,a-1,b,by omega,by omega,by omega,?_⟩
    simp only [fan, sub_smul, one_smul]
    abel
  · exfalso
    apply no_old hs hm hv
    refine Or.inl ⟨i,a,b-1,by omega,by omega,by omega,?_⟩
    simp only [fan, sub_smul, one_smul]
    abel
  · exfalso
    apply no_near hs hv (w := -fan i k (a+1) (b-1))
      (.inr ⟨i,a+1,b-1,by omega,by omega,by omega,rfl⟩) i
    left
    simp only [fan, sub_smul, add_smul, one_smul]
    abel
  · exfalso
    apply no_near hs hv (w := -fan i k (a-1) (b+1))
      (.inr ⟨i,a-1,b+1,by omega,by omega,by omega,rfl⟩) i
    right
    simp only [fan, sub_smul, add_smul, one_smul]
    abel

/- 反过来，每个外层位置都至少有一个前驱，且有一条轴把它和所有旧图形分开。 -/
private lemma born {m k : ℤ} {s : Board} (hs : valid m k s) (hk : 0 ≤ k) {v : Pos}
    (h : shell (k+1) m v) : v ∈ (grow s).1 := by
  refine ⟨?_, clear_shell hs.1 h⟩
  rcases h with ⟨i,a,b,ha,hb,e,rfl⟩ | ⟨i,a,b,ha,hb,e,rfl⟩
  · refine ⟨-fan i k a b, (hs.2.1 _).2 (.inr ⟨i,a,b,ha,hb,e,rfl⟩), i, ?_⟩
    simp only [fan, add_smul, one_smul]
    abel
  · by_cases ht : 0 < a
    · refine ⟨fan i m (a-1) b, (hs.2.1 _).2
        (.inl ⟨i,a-1,b,by omega,hb,by omega,rfl⟩), i+1, ?_⟩
      simp only [fan, sub_smul, one_smul]
      abel
    · refine ⟨fan i m a (b-1), (hs.2.1 _).2
        (.inl ⟨i,a,b-1,ha,by omega,by omega,rfl⟩), i-1, ?_⟩
      simp only [fan, sub_smul, one_smul]
      abel

private lemma origin {p : Pos} : shell 0 0 p ↔ p = 0 := by
  constructor
  · rintro (⟨i,a,b,ha,hb,e,rfl⟩ | ⟨i,a,b,ha,hb,e,rfl⟩) <;>
      have za : a = 0 := by omega
    all_goals
      have zb : b = 0 := by omega
      simp [fan,za,zb]
  · rintro rfl
    exact .inl ⟨0,0,0,le_refl _,le_refl _,by simp,by simp [fan]⟩

private lemma start : valid 0 0 (expansion 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w b hw i
    change (w,b) = ((0:Pos), true) at hw
    cases hw
    simp
  · intro p
    exact origin.symm
  · intro p hp
    change p = 0 at hp
    subst p
    exact rfl
  · intro p hp
    omega

private lemma next_valid {m k : ℤ} {s : Board} (hs : valid m k s) (hk : 0 ≤ k)
    (hm : k ≤ m) : valid (k+1) m (grow s) := by
  refine ⟨next_bounds hs, ?_, ?_, ?_⟩
  · intro v
    refine ⟨?_, born hs hk⟩
    rintro ⟨⟨p,hp,j,rfl⟩,hv⟩
    have h := (hs.2.1 p).1 hp
    by_cases ht : 0 < m
    · rcases canonical h hk with ⟨i,a,b,ha,hb,e,rfl⟩ | ⟨i,a,b,ha,hb,e,rfl⟩
      · exact outerA hs ht i j a b ha hb e hv
      · exact outerB hs ht i j a b ha hb e hv
    · have zm : m = 0 := by omega
      have zk : k = 0 := by omega
      subst m k
      rw [origin] at h
      subst p
      exact .inl ⟨j,0,0,le_refl _,le_refl _,by simp,by simp [fan]⟩
  · intro p hp
    exact .inl ⟨hp,rfl⟩
  · intro p _ hp
    rw [add_sub_cancel_right] at hp
    right
    change (- -p, true) ∈ s.2
    rw [neg_neg]
    exact hs.2.2.1 p ((hs.2.1 p).2 hp)

private lemma layers (n : ℕ) :
    valid (↑((n+1)/2)) (↑(n/2)) (expansion n) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [expansion, show (↑((n.succ+1)/2) : ℤ) = ↑(n/2) + 1 by omega]
    exact next_valid ih (by omega) (by omega)

/- 正中心系数严格为正时，可以从位置向量中读出唯一的中心指标，
   再从相邻的两个坐标读出分拆参数。 -/
private lemma indices (i : Dir) :
    i ≠ i+1 ∧ i ≠ i-1 ∧ i+1 ≠ i-1 := by
  revert i
  decide

private lemma values (i : Dir) (m a b : ℤ) :
    fan i m a b i = m ∧ fan i m a b (i+1) = -a ∧ fan i m a b (i-1) = -b := by
  obtain ⟨h₁,h₂,h₃⟩ := indices i
  simp [fan, ray, h₁,h₂,h₃,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃]

private lemma only_pos {i j : Dir} {m a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < fan i m a b j) : j = i := by
  by_contra ne
  simp [fan, ray, ne] at h
  split_ifs at h <;> omega

private lemma unique_fan {i j : Dir} {m a b c d : ℤ} (hm : 0 < m)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : fan i m a b = fan j m c d) :
    i = j ∧ a = c ∧ b = d := by
  have hij : i = j := only_pos hc hd (by rw [← h, (values ..).1]; exact hm)
  subst j
  have h₁ := congrFun h (i+1)
  have h₂ := congrFun h (i-1)
  rw [(values ..).2.1, (values ..).2.1] at h₁
  rw [(values ..).2.2, (values ..).2.2] at h₂
  exact ⟨rfl,neg_inj.mp h₁,neg_inj.mp h₂⟩

private def onAxis (p : Pos) : Prop := ∀ i, p i = p (-i)

private lemma axis_fan {i : Dir} {m a b : ℤ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    onAxis (fan i m a b) ↔ i = 0 ∧ a = b := by
  constructor
  · intro h
    have hi : -i = i := only_pos ha hb (by rw [← h i, (values ..).1]; exact hm)
    have zi : i = 0 := (by decide : ∀ x : Dir, -x = x → x = 0) i hi
    subst i
    have e := h (0+1)
    rw [show -(0+1:Dir) = 0-1 by decide, (values ..).2.1, (values ..).2.2] at e
    exact ⟨rfl,neg_inj.mp e⟩
  · rintro ⟨rfl,rfl⟩ j
    have h₁ : -j = (1:Dir) ↔ j = -1 := neg_eq_iff_eq_neg
    have h₂ : -j = (-1:Dir) ↔ j = 1 := neg_inj
    simp only [fan, ray, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      zero_add, zero_sub, h₁, h₂, neg_eq_zero]
    ring

private lemma axis_neg (p : Pos) : onAxis (-p) ↔ onAxis p := by
  simp [onAxis]

private def place (flip : Bool) (m k : ℕ) (x : Dir × ℕ) : Pos :=
  let p := fan x.1 m x.2 ((k:ℤ) - x.2)
  if flip then -p else p

private def strip (flip : Bool) (m k l r : ℕ) : Set Pos :=
  place flip m k '' (Set.univ ×ˢ Set.Ico l r)

private lemma strip_finite (flip : Bool) (m k l r : ℕ) :
    (strip flip m k l r).Finite :=
  (Set.finite_univ.prod (Set.finite_Ico l r)).image _

private lemma strip_card (flip : Bool) (m k l r : ℕ)
    (hm : l < r → 0 < m) (hr : r ≤ k+1) :
    (strip flip m k l r).ncard = 5 * (r-l) := by
  unfold strip
  rw [Set.InjOn.ncard_image, Set.ncard_prod, Set.ncard_Ico_nat, Set.ncard_univ,
    Nat.card_eq_fintype_card, ZMod.card]
  rintro ⟨i,a⟩ ⟨_,ha,ha'⟩ ⟨j,c⟩ ⟨_,hc,hc'⟩ h
  change l ≤ a at ha
  change a < r at ha'
  change c < r at hc'
  have hp := hm (by omega)
  have e : fan i m a ((k:ℤ)-a) = fan j m c ((k:ℤ)-c) := by
    cases flip <;> simpa [place] using h
  obtain ⟨h₁,h₂,_⟩ := unique_fan (by omega) (by omega) (by omega) e
  exact Prod.ext h₁ (show a = c by omega)

private lemma strip_axis (flip : Bool) (m k l r : ℕ)
    (hm : l < r → 0 < m) (hr : r ≤ k+1) :
    {p ∈ strip flip m k l r | onAxis p}.ncard =
      if k%2 = 0 ∧ l ≤ k/2 ∧ k/2 < r then 1 else 0 := by
  let q := place flip m k (0,k/2)
  have key (i : Dir) (a : ℕ) (ha : l ≤ a) (ha' : a < r) :
      onAxis (place flip m k (i,a)) ↔ i = 0 ∧ (a:ℤ) = (k:ℤ) - a := by
    have hp := hm (by omega)
    have h := axis_fan (i := i) (m := m) (a := a) (b := (k:ℤ) - a)
      (by omega) (by omega) (by omega)
    cases flip <;> simpa [place,axis_neg] using h
  split
  next ht =>
    have e : {p ∈ strip flip m k l r | onAxis p} = {q} := by
      ext p
      constructor
      · rintro ⟨⟨⟨i,a⟩,⟨_,ha,ha'⟩,rfl⟩,h⟩
        obtain ⟨rfl,e⟩ := (key i a ha ha').1 h
        have ha'' : a = k/2 := by omega
        rw [ha'']
        exact rfl
      · rintro (rfl : p = q)
        exact ⟨⟨(0,k/2),⟨Set.mem_univ _,ht.2⟩,rfl⟩,
          (key 0 (k/2) ht.2.1 ht.2.2).2 ⟨rfl,by omega⟩⟩
    rw [e, Set.ncard_singleton]
  next ht =>
    have e : {p ∈ strip flip m k l r | onAxis p} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨⟨⟨i,a⟩,⟨_,ha,ha'⟩,rfl⟩,h⟩
      have he := ((key i a ha ha').1 h).2
      change l ≤ a at ha
      change a < r at ha'
      omega
    rw [e, Set.ncard_empty]

private lemma partition_layer {m k : ℕ} {s : Board} (h : valid m k s) :
    s.1 = strip false m k 0 (k+1) ∪ strip true k m 1 m := by
  ext p
  rw [h.2.1]
  constructor
  · intro hp
    rcases canonical hp (by omega) with ⟨i,a,b,ha,hb,e,rfl⟩ | ⟨i,a,b,ha,hb,e,rfl⟩
    · left
      refine ⟨(i,a.toNat),⟨Set.mem_univ _,Nat.zero_le _,show a.toNat < k+1 by omega⟩,?_⟩
      simp only [place, Bool.false_eq_true, if_false, Int.toNat_of_nonneg ha]
      rw [show (k:ℤ) - a = b by omega]
    · right
      refine ⟨(i,a.toNat),⟨Set.mem_univ _,show 1 ≤ a.toNat by omega,
        show a.toNat < m by omega⟩,?_⟩
      simp only [place, if_true, Int.toNat_of_nonneg ha.le]
      rw [show (m:ℤ) - a = b by omega]
  · rintro (⟨⟨i,a⟩,⟨_,_,ha⟩,rfl⟩ | ⟨⟨i,a⟩,⟨_,_,ha⟩,rfl⟩)
    · change a < k+1 at ha
      exact Or.inl ⟨i,a,(k:ℤ)-a,by omega,by omega,by omega,rfl⟩
    · change a < m at ha
      exact Or.inr ⟨i,a,(m:ℤ)-a,by omega,by omega,by omega,rfl⟩

private lemma distinct_strips (m k : ℕ) :
    Disjoint (strip false m k 0 (k+1)) (strip true k m 1 m) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨i,a⟩,⟨_,_,ha⟩,rfl⟩ ⟨⟨j,b⟩,⟨_,hb,hb'⟩,e⟩
  change a < k+1 at ha
  change 1 ≤ b at hb
  change b < m at hb'
  change -fan j k b ((m:ℤ)-b) = fan i m a ((k:ℤ)-a) at e
  have h₁ : j+1 = i := by
    apply only_pos (m := m) (a := a) (b := (k:ℤ)-a) (by omega) (by omega)
    rw [← e, Pi.neg_apply, (values ..).2.1]
    omega
  have h₂ : j-1 = i := by
    apply only_pos (m := m) (a := a) (b := (k:ℤ)-a) (by omega) (by omega)
    rw [← e, Pi.neg_apply, (values ..).2.2]
    omega
  exact (indices j).2.2 (h₁.trans h₂.symm)

private lemma layer_counts {s : Board} {m k : ℕ} (h : valid m k s)
    (hm : 0 < m) (hkm : m ≤ k+1) :
    s.1.ncard = 5*(m+k) ∧ {p ∈ s.1 | onAxis p}.ncard =
      (if k%2 = 0 then 1 else 0) + (if m%2 = 0 then 1 else 0) := by
  let A := strip false m k 0 (k+1)
  let B := strip true k m 1 m
  have fa : A.Finite := strip_finite ..
  have fb : B.Finite := strip_finite ..
  have hd : Disjoint A B := distinct_strips m k
  have hu : s.1 = A ∪ B := partition_layer h
  rw [hu]
  constructor
  · rw [Set.ncard_union_eq hd fa fb]
    unfold A B
    rw [strip_card _ _ _ _ _ (fun _ => hm) (by omega),
        strip_card _ _ _ _ _ (by intro; omega) (by omega)]
    omega
  · have hsep : {p ∈ A ∪ B | onAxis p} = {p ∈ A | onAxis p} ∪ {p ∈ B | onAxis p} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      tauto
    have hd' : Disjoint {p ∈ A | onAxis p} {p ∈ B | onAxis p} :=
      hd.mono (fun _ h => h.1) (fun _ h => h.1)
    rw [hsep, Set.ncard_union_eq hd' (fa.sep _) (fb.sep _)]
    unfold A B
    rw [strip_axis _ _ _ _ _ (fun _ => hm) (by omega),
        strip_axis _ _ _ _ _ (by intro; omega) (by omega)]
    split_ifs <;> omega

/- 去重在实际中心上进行。利用 φ 的无理性和每层固定的系数和，
   证明任一层内的几何中心能唯一确定该层的位置向量。 -/
private lemma independent (u v : ℤ) (h : (u:ℝ) + φ * v = 0) :
    u = 0 ∧ v = 0 := by
  have hi : Irrational φ := by
    have hs := (by decide : Nat.Prime 5).irrational_sqrt
    simpa [φ] using (hs.intCast_add 1).div_ratCast (by norm_num : (2:ℚ) ≠ 0)
  by_cases hv : v = 0
  · subst v
    simp at h
    exact ⟨h,rfl⟩
  · exfalso
    apply hi.ne_rational (-u) v
    rw [eq_div_iff (by exact_mod_cast hv : (v:ℝ) ≠ 0), Int.cast_neg]
    linarith

private lemma all_dirs :
    (Finset.univ : Finset Dir) = {0,1,-1,2,-2} := by decide

private lemma sum_shell {m k : ℤ} {p : Pos} (h : shell m k p) :
    ∑ i, p i = m - k := by
  have aux (i : Dir) (t a b : ℤ) : ∑ j, fan i t a b j = t-a-b := by
    simp [fan, ray, Finset.sum_sub_distrib, mul_ite]
  rcases h with ⟨i,a,b,_,_,e,rfl⟩ | ⟨i,a,b,_,_,e,rfl⟩
  · rw [aux]; omega
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, aux]
    omega

private lemma center_zero {p : Pos} (hs : ∑ i, p i = 0) (h : center p = 0) : p = 0 := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (p 1:ℝ) - p (-1) + φ * ((p (-2):ℝ) - p 2) = 0 at hx
  change project p 0 = 0 at hy
  obtain ⟨hx₁,hx₂⟩ := independent (p 1 - p (-1)) (p (-2) - p 2) (by simpa using hx)
  rw [all_dirs] at hs
  unfold project at hy
  rw [all_dirs] at hy
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hs hy
  simp +decide [weight] at hy
  obtain ⟨hy₁,hy₂⟩ := independent (2*p 0 - p 2 - p (-2))
    (p 2 + p (-2) - p 1 - p (-1)) (by push_cast; linarith)
  funext j
  rcases offsets j with rfl|rfl|rfl|rfl|rfl <;> simp only [Pi.zero_apply] <;> omega

private lemma center_inj {s : Board} {m k : ℤ} (h : valid m k s) : s.1.InjOn center := by
  intro p hp q hq e
  apply sub_eq_zero.mp
  apply center_zero
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_shell ((h.2.1 p).1 hp),
      sum_shell ((h.2.1 q).1 hq), sub_self]
  · rw [show center (p-q) = center p - center q by
          apply Prod.ext <;> simp [center]
          ring, e, sub_self]

private def mirror (p : Pos) : Pos := fun i => p (-i)

private lemma mirror_twice (p : Pos) : mirror (mirror p) = p := by
  ext i
  simp [mirror]

private lemma mirror_shell {m k : ℤ} {p : Pos} (h : shell m k p) :
    shell m k (mirror p) := by
  have aux (i : Dir) (t a b : ℤ) : mirror (fan i t a b) = fan (-i) t b a := by
    funext j
    have u : -(i+1) = -i-1 := by abel
    have v : -(i-1) = -i+1 := by abel
    simp only [mirror, fan, Pi.sub_apply, Pi.smul_apply, ray, neg_eq_iff_eq_neg, u, v]
    abel
  rcases h with ⟨i,a,b,ha,hb,e,rfl⟩ | ⟨i,a,b,ha,hb,e,rfl⟩
  · exact .inl ⟨-i,b,a,hb,ha,by omega,aux ..⟩
  · exact .inr ⟨-i,b,a,hb,ha,by omega,congrArg Neg.neg (aux i k a b)⟩

private lemma reflected (p : Pos) : (center (mirror p)).1 = -(center p).1 := by
  simp [center, mirror]
  ring

private lemma axis_iff (p : Pos) : onAxis p ↔ (center p).1 = 0 := by
  constructor
  · intro h
    have hp : mirror p = p := funext fun i => (h i).symm
    have e := reflected p
    rw [hp] at e
    linarith
  · intro h
    obtain ⟨l,r⟩ := independent (p 1 - p (-1)) (p (-2) - p 2) (by simpa [center] using h)
    intro i
    rcases offsets i with rfl|rfl|rfl|rfl|rfl
    · rw [neg_zero]
    · exact sub_eq_zero.mp l
    · rw [neg_neg, sub_eq_zero.mp l]
    · exact (sub_eq_zero.mp r).symm
    · rw [neg_neg, sub_eq_zero.mp r]

/- 反射把几何中心的横坐标变号，因而给出左右两个半平面之间的双射。 -/
private lemma side_count {s : Board} {m k : ℕ} (h : valid m k s) (r : ℕ) :
    2 * {c ∈ center '' s.1 | (if r % 2 = 0 then c.1 else -c.1) < 0}.ncard +
    {p ∈ s.1 | onAxis p}.ncard = s.1.ncard := by
  let x (c : ℝ × ℝ) := if r%2 = 0 then c.1 else -c.1
  let L := {p ∈ s.1 | x (center p) < 0}
  let R := {p ∈ s.1 | 0 < x (center p)}
  let Z := {p ∈ s.1 | onAxis p}
  have fin : s.1.Finite := by
    rw [partition_layer h]
    exact (strip_finite ..).union (strip_finite ..)
  have fl : L.Finite := fin.sep _
  have fr : R.Finite := fin.sep _
  have fz : Z.Finite := fin.sep _
  have hx (p : Pos) : x (center (mirror p)) = -x (center p) := by
    simp only [x, reflected]
    split <;> rfl
  have hz (p : Pos) : onAxis p ↔ x (center p) = 0 := by
    rw [axis_iff]
    unfold x
    split <;> simp
  have hm (p : Pos) (hp : p ∈ s.1) : mirror p ∈ s.1 :=
    (h.2.1 _).2 (mirror_shell ((h.2.1 p).1 hp))
  have pair : mirror '' L = R := by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hp'⟩,rfl⟩
      exact ⟨hm p hp, by rw [hx]; exact neg_pos.mpr hp'⟩
    · rintro ⟨hq,hq'⟩
      exact ⟨mirror q,⟨hm q hq,by rw [hx]; exact neg_neg_of_pos hq'⟩,mirror_twice q⟩
  have eq : R.ncard = L.ncard := by
    rw [← pair, Set.ncard_image_of_injective L (Function.Involutive.injective mirror_twice)]
  have dlr : Disjoint L R := by
    rw [Set.disjoint_left]
    exact fun _ hl hr => lt_asymm hl.2 hr.2
  have dz : Disjoint (L ∪ R) Z := by
    rw [Set.disjoint_left]
    intro p hp hp'
    have e := (hz p).1 hp'.2
    rcases hp with hp|hp
    · exact hp.2.ne e
    · exact hp.2.ne e.symm
  have union_eq : (L ∪ R) ∪ Z = s.1 := by
    ext p
    constructor
    · rintro ((hl | hr) | ha)
      · exact hl.1
      · exact hr.1
      · exact ha.1
    · intro hp
      rcases lt_trichotomy (x (center p)) 0 with hl|he|hr
      · exact .inl (.inl ⟨hp,hl⟩)
      · exact .inr ⟨hp,(hz p).2 he⟩
      · exact .inl (.inr ⟨hp,hr⟩)
  have count := congrArg Set.ncard union_eq
  rw [Set.ncard_union_eq dz (fl.union fr) fz, Set.ncard_union_eq dlr fl fr, eq] at count
  have im : {c ∈ center '' s.1 | x c < 0} = center '' L := by
    ext c
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hl⟩
      exact ⟨p,⟨hp,hl⟩,rfl⟩
    · rintro ⟨p,⟨hp,hl⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,hl⟩
  change 2 * {c ∈ center '' s.1 | x c < 0}.ncard + Z.ncard = _
  rw [im, Set.InjOn.ncard_image ((center_inj h).mono (show L ⊆ s.1 from fun _ hp => hp.1)),
    two_mul]
  exact count

/- 两类边各在分拆参数平分时贡献一个轴上中心。
   相邻两轮的计数差因此可以写成一个二次式与周期项之差的增量。 -/
private def wave (n : ℕ) : ℤ := if n/2%2 = 0 then 1 else -1

private lemma step_count (n : ℕ) :
    4 * (a (n+1) : ℤ) = 4 * (a n : ℤ) + 10*n + 8 + wave n - wave (n+1) := by
  obtain ⟨total,axis⟩ := layer_counts (layers (n+1)) (by omega) (by omega)
  have count := side_count (layers (n+1)) (n+1)
  rw [total,axis] at count
  unfold a
  rw [Finset.sum_range_succ _ (n+1)]
  generalize {c ∈ center '' (expansion (n+1)).1 |
    (if (n+1)%2 = 0 then c.1 else -c.1) < 0}.ncard = t at count ⊢
  unfold wave
  split_ifs at count ⊢ <;> omega

private lemma closed (n : ℕ) :
    4 * (a n : ℤ) = 5*(n:ℤ)^2 + 3*n + 1 - wave n := by
  induction n with
  | zero =>
    have hz : {c ∈ center '' (expansion 0).1 |
        (if (0:ℕ) % 2 = 0 then c.1 else -c.1) < 0} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨⟨p,hp,rfl⟩,hl⟩
      change p = 0 at hp
      subst p
      simp [center] at hl
    unfold a
    rw [Finset.sum_range_one, hz]
    norm_num [wave]
  | succ n ih =>
    rw [step_count, ih]
    push_cast
    ring

private lemma wave_add (n : ℕ) : wave (n+2) = -wave n := by
  unfold wave
  split_ifs <;> omega

private lemma recurrence (n : ℕ) (hn : 5 ≤ n) :
    (a n : ℤ) = 3 * a (n-1) - 4 * a (n-2) + 4 * a (n-3) - 3 * a (n-4) + a (n-5) := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t+5 := ⟨n-5,by omega⟩
  rw [show t+5-1 = t+4 by omega, show t+5-2 = t+3 by omega,
    show t+5-3 = t+2 by omega, show t+5-4 = t+1 by omega, show t+5-5 = t by omega]
  have hw : wave (t+5) = -wave (t+3) := wave_add (t+3)
  have hz : wave (t+4) = -wave (t+2) := wave_add (t+2)
  have hx : wave (t+3) = -wave (t+1) := wave_add (t+1)
  have hy := wave_add t
  have h₀ := closed t
  have h₁ := closed (t+1)
  have h₂ := closed (t+2)
  have h₃ := closed (t+3)
  have h₄ := closed (t+4)
  have h₅ := closed (t+5)
  push_cast at h₁ h₂ h₃ h₄ h₅
  linarith only [hw,hz,hx,hy,h₀,h₁,h₂,h₃,h₄,h₅]

private lemma ordinary :
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 + 1)) =
      -(X * (X ^ 3 + X ^ 2 + X + 2))) := by
  let F := PowerSeries.mk (fun n => (a n : ℤ))
  have poly : F * ((X - 1)^3 * (X^2 + 1)) =
      F * X^5 - C 3 * F * X^4 + C 4 * F * X^3 - C 4 * F * X^2 +
      C 3 * F * X^1 - F := by
    simp only [map_ofNat]
    ring
  have num : -(X * (X^3 + X^2 + X + 2) : PowerSeries ℤ) =
      -(X^4 + X^3 + X^2 + X^1 + X^1) := by ring
  rw [poly,num]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_mul_X_pow', coeff_X_pow, coeff_C_mul,
    F, coeff_mk]
  by_cases hn : 5 ≤ n
  · have h := recurrence n hn
    simp only [if_pos (show 5 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 1 ≤ n by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 1 by omega)]
    omega
  · have h₀ := closed 0
    have h₁ := closed 1
    have h₂ := closed 2
    have h₃ := closed 3
    have h₄ := closed 4
    norm_num [wave] at h₀ h₁ h₂ h₃ h₄
    interval_cases n <;> norm_num <;> omega

private lemma sign_wave (n : ℕ) : (-1 : ℚ)^(n/2) = (wave n : ℚ) := by
  have e : (-1:ℚ)^(n/2) = (-1:ℚ)^(n/2%2) := by
    conv_lhs => rw [← Nat.mod_add_div (n/2) 2, pow_add, pow_mul]
    norm_num
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one (n/2) with h|h <;> norm_num [wave,h]

private lemma trig (n : ℕ) :
    coeff n (cos ℚ + sin ℚ) = (wave n : ℚ) / ↑n.factorial := by
  by_cases h : Even n <;> simp [cos, sin, h, sign_wave]

private lemma qclosed (n : ℕ) :
    4 * (a n : ℚ) = 5*(n:ℚ)^2 + 3*n + 1 - (wave n : ℚ) := by
  exact_mod_cast closed n

private lemma exponential :
    ((4 : PowerSeries ℚ) * PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ)) =
      exp ℚ * (1 + 8 * X + 5 * X ^ 2) - cos ℚ - sin ℚ) := by
  have poly : exp ℚ * (1 + 8 * X + 5 * X^2) =
      exp ℚ + C 8 * exp ℚ * X^1 + C 5 * exp ℚ * X^2 := by
    simp only [map_ofNat]
    ring
  rw [poly, sub_sub, show (4:PowerSeries ℚ) = C 4 by rw [map_ofNat]]
  ext n
  rw [map_sub, trig]
  simp only [map_add, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_exp,
    Algebra.algebraMap_self_apply]
  rw [← mul_div_assoc, qclosed]
  match n with
  | 0 => norm_num [wave]
  | 1 => norm_num [wave]
  | t+2 =>
    rw [if_pos (by omega : 1 ≤ t+2), if_pos (by omega : 2 ≤ t+2),
      show t+2-1 = t+1 by omega, show t+2-2 = t by omega,
      Nat.factorial_succ (t+1), Nat.factorial_succ t]
    push_cast
    have hf : (t.factorial : ℚ) ≠ 0 := by positivity
    have h₁ : (t:ℚ)+1 ≠ 0 := by positivity
    have h₂ : (t:ℚ)+1+1 ≠ 0 := by positivity
    field_simp
    ring

end OMA.S_oeis_a249852_c2

open OMA.S_oeis_a249852_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a249852_c2.main :=
  ⟨recurrence, ordinary, exponential⟩
