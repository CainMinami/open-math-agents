import OMAStatements.S_mo_515131_c2

namespace OMA.S_mo_515131_c2
variable {N : Type} [LinearOrder N] (M : Arithmetic N) (Q X x : Set N) (n : N)

def Good (m a b : N) : Prop :=
  ∀ t, t < m → M.fst t ≤ n → ∃ c d, M.pair t (M.pair c d) ∈ X ∧
    Below M Q c a ∧ Below M Q b d

def Ready (m : N) : Prop :=
  ∃ a b, a ∈ x ∧ Above M Q x b ∧ Good M Q X n m a b

def Hit (m : N) : Prop := M.fst m ≤ n ∧ ClosedAt M Q X m x

/-- 输出列 ⟨i,⟨k,⟨a,b⟩⟩⟩ 取输入闭片 ⟨i,k⟩ 与 [a,b] 的交。
若不能为每个更早的有效闭片找到覆盖 [a,b] 的补集区间，则排除整条实轴。 -/
def Mark (m a b u v : N) : Prop :=
  ¬ Good M Q X n m a b ∨ M.pair m (M.pair u v) ∈ X ∨ v = a ∨ u = b

def Output : Set N := {z |
  let l := M.snd (M.fst z)
  Mark M Q X n (M.pair (M.fst (M.fst z)) (M.fst l))
    (M.fst (M.snd l)) (M.snd (M.snd l)) (M.fst (M.snd z)) (M.snd (M.snd z))}

variable {M Q X x n}

/- 三次算术理解分别给出输出编码、最小数搜索的集合和归纳所用的集合。
量词只绑定模型中的数。 -/
set_option maxHeartbeats 1200000 in
lemma internal (h : ACA₀ M) (hq : Q ∈ M.sets) (hX : X ∈ M.sets) (n : N) :
    Output M Q X n ∈ M.sets ∧ ∀ x ∈ M.sets,
    {m | Hit M Q X x n m} ∈ M.sets ∧
    ∀ r, {m | m ≤ r → Ready M Q X x n m} ∈ M.sets := by
  refine ⟨?_, fun x hx => ⟨?_, fun r => ?_⟩⟩
  all_goals apply h.comp
  dsimp only [Mark, Good, Below]
  rotate_left
  unfold Hit ClosedAt Above Below
  rotate_left
  dsimp only [Ready, Good, Above, Below]
  all_goals
    repeat' first
      | apply Arith.neg
      | apply Arith.imp
      | apply Arith.all
      | apply Arith.ex
      | apply Arith.conj
      | apply Arith.disj
      | apply Arith.le
      | apply Arith.lt
      | apply Arith.eq
      | apply Arith.mem
      | assumption
      | apply Term.var
      | apply Term.const
      | apply Term.pair
      | apply Term.fst
      | apply Term.snd

omit [LinearOrder N] in
lemma bounds (hq : RationalOrder M Q) (hx : RealCut M Q x) :
    ∃ a b, a ∈ x ∧ Above M Q x b := by
  obtain ⟨a, ha⟩ := hx.2.1
  obtain ⟨t, ht⟩ := hx.2.2.1
  obtain ⟨_, b, _, hb⟩ := hq.2.2.2.2.2 t
  exact ⟨a, b, ha, t, ht, hb⟩

omit [LinearOrder N] in
lemma shrink (hq : RationalOrder M Q) (hx : RealCut M Q x)
    {a b c d : N} (ha : a ∈ x) (hb : Above M Q x b)
    (hc : c ∈ x) (hd : Above M Q x d) :
    ∃ u v, u ∈ x ∧ Above M Q x v ∧ Below M Q a u ∧ Below M Q c u ∧
      Below M Q v b ∧ Below M Q v d := by
  have tr := hq.2.2.1
  have tri := hq.2.2.2.1
  have up := hx.2.2.2.2
  have down : ∀ w, Above M Q x w → ∃ v, Above M Q x v ∧ Below M Q v w := by
    rintro w ⟨t, ht, tw⟩
    obtain ⟨v, tv, vw⟩ := hq.2.2.2.2.1 t w tw
    exact ⟨v, ⟨t, ht, tv⟩, vw⟩
  have h₁ : ∃ u ∈ x, Below M Q a u ∧ Below M Q c u := by
    rcases tri a c with ac | rfl | ca
    · obtain ⟨u, hu, cu⟩ := up c hc
      exact ⟨u, hu, tr _ _ _ ac cu, cu⟩
    · obtain ⟨u, hu, au⟩ := up a ha
      exact ⟨u, hu, au, au⟩
    · obtain ⟨u, hu, au⟩ := up a ha
      exact ⟨u, hu, au, tr _ _ _ ca au⟩
  obtain ⟨u, hu, au, cu⟩ := h₁
  rcases tri b d with bd | rfl | db
  · obtain ⟨v, hv, vb⟩ := down b hb
    exact ⟨u, v, hu, hv, au, cu, vb, tr _ _ _ vb bd⟩
  · obtain ⟨v, hv, vb⟩ := down b hb
    exact ⟨u, v, hu, hv, au, cu, vb, vb⟩
  · obtain ⟨v, hv, vd⟩ := down d hd
    exact ⟨u, v, hu, hv, au, cu, tr _ _ _ vd db, vd⟩

/-- 在模型内归纳，逐个缩小含 x 的区间，直到排除首个命中之前的所有有效闭片。 -/
lemma prepare (h : ACA₀ M) (hq : RationalOrder M Q) (hx : RealCut M Q x)
    {r : N} (hi : {m | m ≤ r → Ready M Q X x n m} ∈ M.sets)
    (firstHit : ∀ t, t < r → ¬ Hit M Q X x n t) :
    Ready M Q X x n r := by
  have start : Ready M Q X x n M.zero := by
    obtain ⟨a, b, ha, hb⟩ := bounds hq hx
    exact ⟨a, b, ha, hb, fun t ht => (not_lt_of_ge (h.bottom t) ht).elim⟩
  have step : ∀ m, (m ≤ r → Ready M Q X x n m) →
      M.succ m ≤ r → Ready M Q X x n (M.succ m) := by
    intro m ih hmr
    have mr := lt_of_lt_of_le ((h.step m m).mpr le_rfl) hmr
    obtain ⟨a, b, ha, hb, hg⟩ := ih mr.le
    by_cases hm : M.fst m ≤ n
    · have miss : ¬ ClosedAt M Q X m x := fun hm' => firstHit m mr ⟨hm, hm'⟩
      unfold ClosedAt at miss
      push Not at miss
      obtain ⟨c, d, hcd, hc, hd⟩ := miss
      obtain ⟨u, v, hu, hv, au, cu, vb, vd⟩ := shrink hq hx ha hb hc hd
      refine ⟨u, v, hu, hv, ?_⟩
      intro t ht htn
      rcases ((h.step t m).mp ht).eq_or_lt with rfl | htm
      · exact ⟨c, d, hcd, cu, vd⟩
      obtain ⟨e, f, hef, ea, bf⟩ := hg t htm htn
      exact ⟨e, f, hef, hq.2.2.1 _ _ _ ea au, hq.2.2.1 _ _ _ vb bf⟩
    · refine ⟨a, b, ha, hb, ?_⟩
      intro t ht htn
      rcases ((h.step t m).mp ht).eq_or_lt with rfl | htm
      · exact (hm htn).elim
      exact hg t htm htn
  exact h.induction _ hi (fun _ => start) step r le_rfl

lemma output_iff (h : ACA₀ M) (i k a b : N) :
    ClosedAt M Q (Output M Q X n) (M.pair i (M.pair k (M.pair a b))) x ↔
      ∀ u v, Mark M Q X n (M.pair i k) a b u v → u ∈ x → ¬ Above M Q x v := by
  simp only [ClosedAt, Output, Set.mem_ofPred_eq, h.left, h.right]

/-- 任意保留下来的点都命中原闭片，且此前没有命中其他有效闭片。 -/
lemma survive (h : ACA₀ M) (hq : RationalOrder M Q) (hx : RealCut M Q x)
    {i : N} (hy : SigmaAt M Q (Output M Q X n) i x) :
    ∃ k, ClosedAt M Q X (M.pair i k) x ∧ ∀ t, t < M.pair i k → ¬ Hit M Q X x n t := by
  obtain ⟨l, hl⟩ := hy
  rw [← h.unpack l, ← h.unpack (M.snd l)] at hl
  have hs := (output_iff h _ _ _ _).mp hl
  let a := M.fst (M.snd l)
  let b := M.snd (M.snd l)
  obtain ⟨u, v, hu, hv⟩ := bounds hq hx
  have hg : Good M Q X n (M.pair i (M.fst l)) a b := by
    by_contra bad
    exact hs u v (.inl bad) hu hv
  have ha : ¬ Above M Q x a := hs u a (.inr (.inr (.inl rfl))) hu
  have hb : b ∉ x := fun hh => hs b v (.inr (.inr (.inr rfl))) hh hv
  refine ⟨M.fst l, fun c d he => hs c d (.inr (.inl he)), ?_⟩
  rintro t ht ⟨htn, htx⟩
  obtain ⟨c, d, he, ca, bd⟩ := hg t ht htn
  have hc : c ∈ x := by
    by_contra hcx
    exact ha ⟨c, hcx, ca⟩
  exact htx c d he hc ⟨b, hb, bd⟩

lemma coded (h : ACA₀ M) : CodedReduction M := by
  intro Q hq n X hX cover
  obtain ⟨hout, aux⟩ := internal h hq.1 hX n
  refine ⟨Output M Q X n, hout, ?_, ?_⟩
  · intro i _ x hx hy
    obtain ⟨k, hk, _⟩ := survive h hq hx hy
    exact ⟨k, hk⟩
  intro x hx
  obtain ⟨hh, hi⟩ := aux x hx.1
  obtain ⟨i, hin, k, hk⟩ := cover x hx
  have hex : ∃ m, Hit M Q X x n m := ⟨M.pair i k, by rwa [h.left], hk⟩
  obtain ⟨r, hr, minimal⟩ := h.least _ hh hex
  change Hit M Q X x n r at hr
  change ∀ t, t < r → ¬ Hit M Q X x n t at minimal
  obtain ⟨a, b, ha, hb, hg⟩ := prepare h hq hx (hi r) minimal
  refine ⟨M.fst r, ⟨hr.1, M.pair (M.snd r) (M.pair a b), ?_⟩, ?_⟩
  · apply (output_iff h _ _ _ _).mpr
    rw [h.unpack]
    intro u v hm hu hv
    rcases hm with bad | he | rfl | rfl
    · exact bad hg
    · exact hr.2 u v he hu hv
    · obtain ⟨t, ht, htv⟩ := hv
      exact ht (hx.2.2.2.1 _ _ htv ha)
    · obtain ⟨t, ht, htu⟩ := hb
      exact ht (hx.2.2.2.1 _ _ htu hu)
  · rintro j ⟨hjn, hj⟩
    obtain ⟨l, hl, early⟩ := survive h hq hx hj
    rcases lt_trichotomy (M.pair j l) r with lt | eq | gt
    · exact (minimal _ lt ⟨by rwa [h.left], hl⟩).elim
    · rw [← eq, h.left]
    · exact (early r gt hr).elim

/- 无编码情形只用闭片本身。附加指标 s 给出与此前有限个闭片的并之间的正距离下界。 -/
def gapPiece (F : ℕ → Set ℝ) (m s : ℕ) : Set ℝ :=
  F m ∩ ⋂ y ∈ (⋃ t ∈ Finset.range m, F t), {x | 1 / ((s : ℝ) + 1) ≤ dist x y}

lemma gap_closed {F : ℕ → Set ℝ} (hf : ∀ m, IsClosed (F m)) (m s : ℕ) :
    IsClosed (gapPiece F m s) := by
  refine (hf m).inter (isClosed_iInter fun y => isClosed_iInter fun _ => ?_)
  exact isClosed_le continuous_const (continuous_id.dist continuous_const)

lemma gap_iff {F : ℕ → Set ℝ} (hf : ∀ m, IsClosed (F m)) (m : ℕ) (x : ℝ) :
    (∃ s, x ∈ gapPiece F m s) ↔ x ∈ F m ∧ ∀ t < m, x ∉ F t := by
  let E := ⋃ t ∈ Finset.range m, F t
  have hc : IsClosed E := isClosed_biUnion_finset fun t _ => hf t
  constructor
  · rintro ⟨s, hm, hs⟩
    refine ⟨hm, ?_⟩
    intro t ht hx
    have he : x ∈ E := Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr ht, hx⟩
    have hle : 1 / ((s : ℝ) + 1) ≤ dist x x := Set.mem_iInter₂.mp hs x he
    rw [dist_self] at hle
    exact (not_le_of_gt (by positivity)) hle
  · rintro ⟨hm, early⟩
    have he : x ∈ Eᶜ := by
      intro hh
      obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.mp hh
      exact early t (Finset.mem_range.mp ht) hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x he
    obtain ⟨s, hs⟩ := exists_nat_one_div_lt hε
    refine ⟨s, hm, Set.mem_iInter₂.mpr ?_⟩
    intro y hy
    change 1 / ((s : ℝ) + 1) ≤ dist x y
    by_contra! hlt
    exact hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt.trans hs)) hy

lemma uncoded : UncodedReduction := by
  intro n X closed cover
  let owner (m : ℕ) : Fin (n+1) :=
    ⟨(Nat.unpair m).1 % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let F (m : ℕ) := X (owner m) (Nat.unpair m).2
  have hf : ∀ m, IsClosed (F m) := fun m => closed _ _
  let Y (i : Fin (n+1)) (l : ℕ) :=
    if owner (Nat.unpair l).1 = i then gapPiece F (Nat.unpair l).1 (Nat.unpair l).2
    else ∅
  have hy (i : Fin (n+1)) (x : ℝ) :
      (∃ l, x ∈ Y i l) ↔ ∃ m, owner m = i ∧ x ∈ F m ∧ ∀ t < m, x ∉ F t := by
    constructor
    · rintro ⟨l, hl⟩
      unfold Y at hl
      split at hl
      · rename_i hi
        exact ⟨_, hi, (gap_iff hf _ x).mp ⟨_, hl⟩⟩
      · exact False.elim hl
    · rintro ⟨m, hi, hm⟩
      obtain ⟨s, hs⟩ := (gap_iff hf m x).mpr hm
      exact ⟨Nat.pair m s, by simpa only [Y, Nat.unpair_pair, if_pos hi] using hs⟩
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro i l
    unfold Y
    split
    · exact gap_closed hf _ _
    · exact isClosed_empty
  · intro i x hx
    obtain ⟨m, rfl, hm, _⟩ := (hy i x).mp hx
    exact ⟨(Nat.unpair m).2, hm⟩
  · intro x
    obtain ⟨i, k, hx⟩ := cover x
    have ho : owner (Nat.pair i.val k) = i := by
      apply Fin.ext
      simp only [owner, Nat.unpair_pair, Nat.mod_eq_of_lt i.isLt]
    have hex : ∃ m, x ∈ F m :=
      ⟨Nat.pair i.val k, by simpa only [F, ho, Nat.unpair_pair] using hx⟩
    classical
    let r := Nat.find hex
    have hr : x ∈ F r := Nat.find_spec hex
    have er : ∀ t < r, x ∉ F t := fun t ht => Nat.find_min hex ht
    refine ⟨owner r, (hy _ x).mpr ⟨r, rfl, hr, er⟩, ?_⟩
    intro j hj
    obtain ⟨m, rfl, hm, em⟩ := (hy j x).mp hj
    have eq : m = r := le_antisymm (le_of_not_gt fun ht => em r ht hr)
      (le_of_not_gt fun ht => er m ht hm)
    exact congrArg owner eq

end OMA.S_mo_515131_c2

open OMA.S_mo_515131_c2

theorem OMA.solution : type_of% @OMA.S_mo_515131_c2.main :=
  ⟨fun _ _ _ h => coded h, uncoded⟩
