import OMAStatements.S_oeis_a282166_c2

/-!
取 s = m + 4。一条有向边 (i,j) 的权重为 s - i - j。序列和的两倍等于
边数乘 s，减去总权重，再加首尾两项。G 是所有正权边的总权重。

当边数为奇数且首尾都小于 s/2 时，同侧边的数目为奇数。正权边集对称，
其中同侧边的数目为偶数。每条同侧边的权重绝对值至少为 1 + s%2。
引理 tilt 在同侧边上把权重加减这个常数，量化奇偶性造成的损失。

构造时先取全部正权边，再从零权层选择若干对边。奇数条边的情形还要
替换局部的双向边，使其成为一个有向三角形。所有回路均从 1 出发并回到 1。
-/

open OMA.S_oeis_a282166_c2 Finset

namespace EdgeMin

abbrev E := ℕ × ℕ

def good (p : E) : Prop := 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≠ p.2

def gain (s : ℕ) (p : E) : ℤ := (s : ℤ) - p.1 - p.2

inductive Walk : ℕ → ℕ → Finset E → Prop
  | nil (x : ℕ) (h : 0 < x) : Walk x x ∅
  | step {x y z : ℕ} {D : Finset E} (h : good (x,y)) (fresh : (x,y) ∉ D)
      (rest : Walk y z D) : Walk x z (insert (x,y) D)

variable {x y z a b c s : ℕ} {D U C : Finset E}

lemma Walk.edges (w : Walk x y D) : ∀ p ∈ D, good p := by
  induction w with
  | nil => simp
  | step h _ _ ih =>
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact h
    · exact ih p hp

lemma Walk.ends (w : Walk x y D) : 0 < x ∧ 0 < y := by
  induction w with
  | nil _ h => exact ⟨h,h⟩
  | step h _ _ ih => exact ⟨h.1, ih.2⟩

def represents (s x y : ℕ) (D : Finset E) (l : List ℕ) : Prop :=
  (pairs (x :: l)).toFinset = D ∧ l.length = D.card ∧
  2 * ((x :: l).sum : ℤ) = (s : ℤ) * D.card - (∑ p ∈ D, gain s p) + x + y

lemma unpack (s x : ℕ) (l : List ℕ) (h : valid (x :: l)) :
    ∃ y D, Walk x y D ∧ represents s x y D l := by
  induction l generalizing x with
  | nil =>
    exact ⟨x, ∅, .nil _ (h.1 x (by simp)), by simp [represents, pairs]; ring⟩
  | cons a l ih =>
    have ep : pairs (x :: a :: l) = (x,a) :: pairs (a :: l) := rfl
    obtain ⟨hp, hn, hd⟩ := h
    rw [ep, List.nodup_cons] at hd
    rw [ep] at hn
    obtain ⟨y,D,w,eq,len,wt⟩ := ih a
      ⟨fun i hi => hp i (by simp [hi]), fun p h => hn p (by simp [h]), hd.2⟩
    have fr : (x,a) ∉ D := by rw [← eq, List.mem_toFinset]; exact hd.1
    refine ⟨y, _, .step ⟨hp x (by simp), hp a (by simp), hn _ (by simp)⟩ fr w,
      by rw [ep, List.toFinset_cons, eq], by simp [len,fr], ?_⟩
    rw [sum_insert fr, card_insert_of_notMem fr]
    simp only [List.sum_cons, Nat.cast_add, Nat.cast_one, gain] at wt ⊢
    linarith

lemma Walk.pack (w : Walk x y D) (s : ℕ) :
    ∃ l, valid (x :: l) ∧ represents s x y D l := by
  induction w with
  | nil x hx => exact ⟨[], by simp [valid, pairs, hx], by simp [represents,pairs]; ring⟩
  | @step x a y D hg fr _ ih =>
    obtain ⟨l,⟨hp, hn, hd⟩,eq,len,wt⟩ := ih
    have ep : pairs (x :: a :: l) = (x,a) :: pairs (a :: l) := rfl
    refine ⟨a :: l, ⟨?_,?_,?_⟩, by rw [ep, List.toFinset_cons, eq],
      by simp [len,fr], ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hg.1
      · exact hp i hi
    · rw [ep]
      intro p h
      rcases List.mem_cons.mp h with rfl | h
      · exact hg.2.2
      · exact hn p h
    · rw [ep, List.nodup_cons]
      exact ⟨by rw [← List.mem_toFinset, eq]; exact fr,hd⟩
    · rw [sum_insert fr, card_insert_of_notMem fr]
      simp only [List.sum_cons, Nat.cast_add, Nat.cast_one, gain] at wt ⊢
      linarith

lemma Walk.join (w : Walk x y D) (v : Walk y z C) (h : Disjoint D C) :
    Walk x z (D ∪ C) := by
  induction w with
  | nil => simpa
  | step hg hf _ ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union]
    exact .step hg (by simp [hf,h.1]) (ih v h.2)

lemma Walk.splice (w : Walk x y D) (v : Walk a a C) (h : Disjoint C D)
    (ha : x = a ∨ ∃ t, (a,t) ∈ D) : Walk x y (C ∪ D) := by
  induction w with
  | nil x hx =>
    simp at ha
    subst a
    simpa
  | @step x b y D hg hf rest ih =>
    by_cases e : x = a
    · subst a
      exact v.join (.step hg hf rest) h
    rw [disjoint_insert_right] at h
    rw [union_insert]
    refine .step hg (by simp [hf,h.1]) (ih h.2 (Or.inr ?_))
    obtain ⟨t, ht⟩ := ha.resolve_left e
    exact ⟨t, (mem_insert.mp ht).resolve_left fun he => e (congrArg Prod.fst he.symm)⟩

def both (U : Finset E) := U ∪ U.image Prod.swap

def ordered (U : Finset E) := ∀ p ∈ U, 0 < p.1 ∧ p.1 < p.2

lemma mem_both {p : E} : p ∈ both U ↔ p ∈ U ∨ p.swap ∈ U := by
  simp [both, Prod.swap_eq_iff_eq_swap]

lemma sep (h : ordered U) : Disjoint U (U.image Prod.swap) := by
  refine disjoint_left.mpr fun p hp hm => ?_
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  exact (h q hq).2.not_gt (h _ hp).2

lemma size_both (h : ordered U) : (both U).card = 2 * U.card := by
  rw [both, card_union_of_disjoint (sep h), card_image_of_injective _ Prod.swap_injective,
    two_mul]

lemma sum_both (h : ordered U) (f : E → ℤ) (hf : ∀ p, f p.swap = f p) :
    ∑ p ∈ both U, f p = 2 * ∑ p ∈ U, f p := by
  rw [both, sum_union (sep h), sum_image (Prod.swap_injective.injOn), two_mul]
  simp_rw [hf]

lemma tour (U : Finset E) (h : ordered U)
    (star : ∀ p ∈ U, p.1 ≠ 1 → (1,p.1) ∈ U) : Walk 1 1 (both U) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases emp : U = ∅
    · simpa [emp, both] using Walk.nil 1 (by decide)
    obtain ⟨⟨a,b⟩,hab,pick⟩ : ∃ p ∈ U, p.1 ≠ 1 ∨ ∀ q ∈ U, q.1 = 1 := by
      by_cases e : ∀ q ∈ U, q.1 = 1
      · obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr emp
        exact ⟨p,hp,.inr e⟩
      push Not at e
      obtain ⟨p,hp,ne⟩ := e
      exact ⟨p,hp,.inl ne⟩
    obtain ⟨ha,lt⟩ : 0 < a ∧ a < b := h _ hab
    have w := ih (U.erase (a,b)) (erase_ssubset hab)
      (fun p hp => h p (mem_erase.mp hp).2) (by
        intro p hp ne
        have pm := (mem_erase.mp hp).2
        refine mem_erase.mpr ⟨?_, star p pm ne⟩
        rcases pick with n | all
        · exact fun eq => n (congrArg Prod.fst eq.symm)
        · exact (ne (all p pm)).elim)
    have v : Walk a a {(a,b),(b,a)} :=
      .step ⟨ha,by dsimp; omega,lt.ne⟩ (by simp [lt.ne])
        (.step ⟨by dsimp; omega,ha,lt.ne'⟩ (by simp) (.nil a ha))
    have hn : (b,a) ∉ U := fun hm => lt.not_gt (h _ hm).2
    have dis : Disjoint ({(a,b),(b,a)} : Finset E) (both (U.erase (a,b))) := by
      simp [disjoint_insert_left, mem_both,hn]
    have hit : 1 = a ∨ ∃ t, (a,t) ∈ both (U.erase (a,b)) := by
      by_cases e : a = 1
      · exact .inl e.symm
      exact .inr ⟨1, mem_both.mpr (.inr (mem_erase.mpr
        ⟨fun eq => e (congrArg Prod.fst eq.symm), star (a,b) hab e⟩))⟩
    have eq : {(a,b),(b,a)} ∪ both (U.erase (a,b)) = both U := by
      conv => rhs; rw [← insert_erase hab]
      simp [both, union_insert, insert_union, insert_comm]
    rw [← eq]
    exact w.splice v dis hit

/- 用较小的端点在前的有序对表示一条无向边。 -/
def cheap (s : ℕ) : Finset E :=
  ((range s) ×ˢ (range s)).filter (fun p => 0 < p.1 ∧ p.1 < p.2 ∧ p.1 + p.2 < s)

def layer (s : ℕ) : Finset E :=
  (Icc 1 ((s-1)/2)).image (fun i => (i,s-i))

lemma cheap_mem {p : E} :
    p ∈ cheap s ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.1 + p.2 < s := by
  simp only [cheap, mem_filter, mem_product, mem_range]
  omega

lemma layer_mem {p : E} :
    p ∈ layer s ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.1 + p.2 = s := by
  rcases p with ⟨i,j⟩
  simp only [layer, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨k,h,rfl,rfl⟩
    omega
  · intro h
    exact ⟨i, by omega, rfl, by omega⟩

lemma layer_card (s : ℕ) : (layer s).card = (s-1)/2 := by
  rw [layer, card_image_of_injective _ (by
    intro i j eq
    exact congrArg Prod.fst eq), Nat.card_Icc]
  omega

lemma cheap_order (s : ℕ) : ordered (cheap s) :=
  fun _ hp => ⟨(cheap_mem.mp hp).1, (cheap_mem.mp hp).2.1⟩

lemma split_cheap (s : ℕ) : cheap (s+1) = cheap s ∪ layer s := by
  ext p
  rw [mem_union,cheap_mem,cheap_mem,layer_mem]
  omega

lemma separate (s : ℕ) : Disjoint (cheap s) (layer s) := by
  apply disjoint_left.mpr
  intro p h k
  exact (cheap_mem.mp h).2.2.ne (layer_mem.mp k).2.2

lemma cheap_card (s : ℕ) :
    (cheap (s+1)).card = (cheap s).card + (layer s).card := by
  rw [split_cheap, card_union_of_disjoint (separate s)]

lemma zero_layer (V : Finset E) (h : V ⊆ layer s) : ∑ p ∈ V, gain s p = 0 := by
  apply sum_eq_zero
  intro p hp
  have := (layer_mem.mp (h hp)).2.2
  unfold gain
  omega

def G (s : ℕ) : ℤ := 2 * ∑ p ∈ cheap s, gain s p

lemma G_step (s : ℕ) : G (s+1) = G s + 2 * (cheap (s+1)).card := by
  have eq : gain (s+1) = fun p => gain s p + 1 := by
    funext p
    simp [gain]
    ring
  unfold G
  rw [eq, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, split_cheap,
    sum_union (separate s), zero_layer _ (Subset.refl _)]
  ring

lemma counts (m : ℕ) :
    4 * ((cheap (m+4)).card : ℤ) = ((m : ℤ) + 2)^2 - ↑(m%2) ∧
    12 * G (m+4) = 24 + 2*(m : ℤ)^3 + 15*(m : ℤ)^2 + 34*m - 3*↑(m%2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m.succ + 4 = m+4+1 by omega, G_step]
    have t : (↑((m+4-1)/2) : ℤ) * 2 = (m : ℤ) + 2 + ↑(m%2) := by omega
    have e : (↑(m.succ%2) : ℤ) = 1 - ↑(m%2) := by omega
    rw [cheap_card, layer_card, Nat.cast_add, e, Nat.cast_succ]
    constructor <;> linarith [ih.1,ih.2]

lemma minus_pow (m : ℕ) : (-1 : ℚ)^m = 1 - 2 * (↑(m%2) : ℚ) := by
  have h : (-1 : ℚ)^m = (-1 : ℚ)^(m%2) := by
    conv => lhs; rw [← Nat.mod_add_div m 2, pow_add, pow_mul]
    norm_num
  rw [h]
  rcases show m%2 = 0 ∨ m%2 = 1 by omega with e | e <;> norm_num [e]

lemma cutoff (m : ℕ) :
    threshold m = 2 * ((cheap (m+4)).card : ℚ) - 1 - ↑(m%2) := by
  have h : 4 * ((cheap (m+4)).card : ℚ) = ((m : ℚ) + 2)^2 - ↑(m%2) := by
    exact_mod_cast (counts m).1
  unfold threshold
  rw [minus_pow]
  linarith

lemma value (n m : ℕ) :
    2 * prediction n m = ((m+4 : ℕ) : ℚ) * ((n : ℚ)-1) - ↑(G (m+4)) + 2 +
      (1 - (↑(n%2) : ℚ)) * (2 + ↑(m%2)) := by
  have h : 12 * (G (m+4) : ℚ) =
      24 + 2*(m : ℚ)^3 + 15*(m : ℚ)^2 + 34*m - 3*↑(m%2) := by
    exact_mod_cast (counts m).2
  unfold prediction
  rw [minus_pow]
  push_cast
  linarith

/- 对于奇数条边，用分区内的边数校正按权重排序所得的下界。 -/
def side (s i : ℕ) : ℤ := if 2*i < s then 0 else 1

def internal (s : ℕ) (p : E) : ℤ := if side s p.1 = side s p.2 then 1 else 0

lemma Walk.parity (w : Walk x y D) (s : ℕ) :
    (∑ p ∈ D, internal s p) % 2 = ((D.card : ℤ) + side s x + side s y) % 2 := by
  induction w with
  | nil x _ => simp [side]; split <;> decide
  | @step x y z D h fr _ ih =>
    rw [sum_insert fr, card_insert_of_notMem fr]
    have he : internal s (x,y) % 2 = (1 + side s x + side s y) % 2 := by
      simp only [internal, side]
      split_ifs <;> norm_num at *
    rw [Int.add_emod, he, ih, ← Int.add_emod, Nat.cast_add, Nat.cast_one,
      show 1 + side s x + side s y + (↑D.card + side s y + side s z) =
        ↑D.card + 1 + side s x + side s z + side s y * 2 by ring,
      Int.add_mul_emod_self_right]

lemma exchange (f : E → ℤ) (F D : Finset E)
    (pos : ∀ p ∈ F, 0 ≤ f p) (neg : ∀ p ∈ D, p ∉ F → f p ≤ 0) :
    ∑ p ∈ D, f p ≤ ∑ p ∈ F, f p := by
  have h : ∑ p ∈ D ∩ F, f p ≤ ∑ p ∈ F, f p :=
    sum_le_sum_of_subset_of_nonneg (inter_subset_right) (fun p hp _ => pos p hp)
  have h' : ∑ p ∈ D ∩ F, -f p ≤ ∑ p ∈ D, -f p := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_left
    intro p hp hn
    exact neg_nonneg.mpr (neg p hp fun hm => hn (mem_inter.mpr ⟨hp,hm⟩))
  rw [sum_neg_distrib, sum_neg_distrib] at h'
  exact (neg_le_neg_iff.mp h').trans h

lemma full_mem {p : E} :
    p ∈ both (cheap s) ↔ good p ∧ p.1 + p.2 < s := by
  simp only [mem_both,cheap_mem,Prod.fst_swap,Prod.snd_swap,good]
  omega

lemma tilt (w : Walk x y D) (s : ℕ) (k : ℤ)
    (hk : -(1 + (↑(s%2) : ℤ)) ≤ k ∧ k ≤ 1 + ↑(s%2)) :
    (∑ p ∈ D, gain s p) + k * (∑ p ∈ D, internal s p) ≤
    G s + k * (2 * ∑ p ∈ cheap s, internal s p) := by
  have h : ∑ p ∈ D, (gain s p + k * internal s p) ≤
      ∑ p ∈ both (cheap s), (gain s p + k * internal s p) := by
    apply exchange
    · intro p hp
      obtain ⟨⟨h1,h2,hne⟩,hlt⟩ := full_mem.mp hp
      unfold gain internal side
      split_ifs <;> simp only [mul_one,mul_zero] <;> omega
    · intro p hp hn
      obtain ⟨h1,h2,hne⟩ := w.edges p hp
      have hge : s ≤ p.1 + p.2 := le_of_not_gt fun hlt =>
        hn (full_mem.mpr ⟨w.edges p hp,hlt⟩)
      unfold gain internal side
      split_ifs <;> simp only [mul_one,mul_zero] <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_both (cheap_order s) (gain s) (by intro p; simp [gain]; ring),
    sum_both (cheap_order s) (internal s) (by intro p; simp [internal,eq_comm])] at h
  exact h

lemma lower (w : Walk x y D) (hs : 5 ≤ s) :
    G s + x + y ≥ (∑ p ∈ D, gain s p) + 2 +
      (↑(D.card%2) : ℤ) * (2 + ↑(s%2)) - ↑(D.card%2) := by
  have base := tilt w s 0 (by omega)
  simp only [zero_mul,add_zero] at base
  obtain ⟨hx,hy⟩ := w.ends
  rcases show D.card%2 = 0 ∨ D.card%2 = 1 by omega with e | e
  · rw [e]
    simp only [Nat.cast_zero,zero_mul]
    omega
  rw [e,Nat.cast_one,one_mul]
  by_cases high : 4 ≤ x + y ∨ 2*x ≥ s ∨ 2*y ≥ s
  · omega
  have par := w.parity s
  rw [show side s x = 0 from if_pos (by omega),
      show side s y = 0 from if_pos (by omega)] at par
  rcases show s%2 = 0 ∨ s%2 = 1 by omega with es | es
  · have pos := tilt w s 1 (by omega)
    have neg := tilt w s (-1) (by omega)
    omega
  · have pos := tilt w s 2 (by omega)
    have neg := tilt w s (-2) (by omega)
    omega

/- 在双向遍历以外插入一个三角形，共增加三条有向边。 -/
lemma triangle (s : ℕ) (h : ordered U)
    (star : ∀ p ∈ U, p.1 ≠ 1 → (1,p.1) ∈ U)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hit : a = 1 ∨ (1,a) ∈ U)
    (ab : (a,b) ∉ U) (bc : (b,c) ∉ U) (ac : (a,c) ∉ U) :
    ∃ D, Walk 1 1 D ∧ D.card = 2 * U.card + 3 ∧
      (∑ p ∈ D, gain s p) = 2 * (∑ p ∈ U, gain s p) +
        gain s (a,b) + gain s (b,c) + gain s (c,a) := by
  have hac := hab.trans hbc
  have ba : (b,a) ∉ U := fun hm => hab.not_gt (h _ hm).2
  have cb : (c,b) ∉ U := fun hm => hbc.not_gt (h _ hm).2
  have ca : (c,a) ∉ U := fun hm => hac.not_gt (h _ hm).2
  have v : Walk a a {(a,b),(b,c),(c,a)} :=
    .step ⟨ha,ha.trans hab,hab.ne⟩ (by simp [hab.ne,hac.ne])
      (.step ⟨ha.trans hab,ha.trans hac,hbc.ne⟩ (by simp [hbc.ne])
        (.step ⟨ha.trans hac,ha,hac.ne'⟩ (by simp) (.nil _ ha)))
  have dis : Disjoint ({(a,b),(b,c),(c,a)} : Finset E) (both U) := by
    simp [disjoint_insert_left, mem_both,ab,bc,ac,ba,cb,ca]
  have ok : 1 = a ∨ ∃ t, (a,t) ∈ both U :=
    hit.elim (fun e => .inl e.symm) fun hp => .inr ⟨1,mem_both.mpr (.inr hp)⟩
  refine ⟨_,(tour U h star).splice v dis ok, ?_, ?_⟩
  · rw [card_union_of_disjoint dis,size_both h]
    simp [hab.ne,hbc.ne,hac.ne,add_comm]
  · rw [sum_union dis, sum_both h _ (by intro p; simp [gain]; ring)]
    simp [hab.ne,hbc.ne,hac.ne]
    ring

def target (s l : ℕ) : Prop :=
  ∃ D, Walk 1 1 D ∧ D.card = l ∧
    (∑ p ∈ D, gain s p) = G s - ↑(l%2) * (2 + (↑(s%2) : ℤ))

lemma even_walk (hs : 5 ≤ s) (V : Finset E) (hv : V ⊆ layer s) :
    target s (2 * (cheap s).card + 2 * V.card) := by
  let U := cheap s ∪ V
  have sub : U ⊆ cheap (s+1) := by
    rw [split_cheap]
    exact union_subset_union (Subset.refl _) hv
  have h : ordered U := fun p hp => cheap_order _ p (sub hp)
  have star : ∀ p ∈ U, p.1 ≠ 1 → (1,p.1) ∈ U := by
    intro p hp ne
    have := cheap_mem.mp (sub hp)
    apply mem_union_left
    rw [cheap_mem]
    dsimp
    omega
  have dis := (separate s).mono_right hv
  refine ⟨_,tour U h star, ?_, ?_⟩
  · rw [size_both h,show U = cheap s ∪ V from rfl,card_union_of_disjoint dis]
    ring
  · rw [sum_both h _ (by intro p; simp [gain]; ring)]
    unfold U G
    rw [sum_union dis,zero_layer V hv,show (2 * (cheap s).card + 2 * V.card)%2 = 0 by omega]
    simp

lemma chooseSubset {s : Finset E} {n : ℕ} (h : n ≤ s.card) :
    ∃ V ⊆ s, V.card = n := by
  obtain ⟨V,hV⟩ := (powersetCard_nonempty.mpr h)
  exact ⟨V,mem_powersetCard.mp hV⟩

/- 在已有的便宜边中删掉一对方向，改走三角形，净增一条边。
   三角形占用当前层的一条无向边，余下的任选 k 条。 -/
lemma odd_more (hs : 5 ≤ s) (k : ℕ) (hk : k < (layer s).card) :
    target s (2 * (cheap s).card + 2 * k + 1) := by
  let a := s/2 - 1
  let b := s-a-1
  let c := s-a
  have ha : 0 < a := by omega
  have hab : a < b := by omega
  have hbc : b < c := by omega
  have hab' : (a,b) ∈ cheap s := cheap_mem.mpr (by dsimp; omega)
  have hac' : (a,c) ∈ layer s := layer_mem.mpr (by dsimp; omega)
  obtain ⟨V, hv, vk⟩ := chooseSubset
    (s := (layer s).erase (a,c)) (n := k) (by rw [card_erase_of_mem hac']; omega)
  have vl : V ⊆ layer s := hv.trans (erase_subset _ _)
  let U := (cheap s).erase (a,b) ∪ V
  have sub : U ⊆ cheap (s+1) := by
    rw [split_cheap]
    exact union_subset_union (erase_subset _ _) vl
  have h : ordered U := fun p hp => cheap_order _ p (sub hp)
  have root : ∀ i : ℕ, 1 < i → 2*i < s → (1,i) ∈ U := by
    intro i hi hi'
    apply mem_union_left
    simp only [mem_erase,cheap_mem,ne_eq,Prod.mk.injEq]
    omega
  have star : ∀ p ∈ U, p.1 ≠ 1 → (1,p.1) ∈ U := by
    intro p hp ne
    have := cheap_mem.mp (sub hp)
    exact root _ (by omega) (by omega)
  have hit : a = 1 ∨ (1,a) ∈ U := by
    by_cases e : a = 1
    · exact .inl e
    exact .inr (root _ (by omega) (by omega))
  have ab : (a,b) ∉ U := by
    intro hp
    have := (layer_mem.mp (vl ((mem_union.mp hp).resolve_left (notMem_erase _ _)))).2.2
    dsimp at this
    omega
  have bc : (b,c) ∉ U := by
    intro hp
    have := (cheap_mem.mp (sub hp)).2.2
    dsimp at this
    omega
  have ac : (a,c) ∉ U := by
    intro hp
    rcases mem_union.mp hp with hm | hm
    · exact disjoint_left.mp (separate s) (mem_erase.mp hm).2 hac'
    · exact (mem_erase.mp (hv hm)).1 rfl
  have dis := ((separate s).mono_left (erase_subset (a,b) _)).mono_right vl
  obtain ⟨D,w,sz,wt⟩ := triangle s h star ha hab hbc hit ab bc ac
  refine ⟨D,w,?_,?_⟩
  · unfold U at sz
    rw [card_union_of_disjoint dis, card_erase_of_mem hab',vk] at sz
    have := card_pos.mpr (show (cheap s).Nonempty from ⟨_,hab'⟩)
    omega
  · unfold U at wt
    rw [sum_union dis,zero_layer _ vl, sum_erase_eq_sub hab'] at wt
    rw [wt,show (2 * (cheap s).card + 2 * k + 1)%2 = 1 by omega,Nat.cast_one,one_mul]
    unfold G
    have g1 : gain s (a,b) = 1 := by simp only [gain]; omega
    have g2 : gain s (b,c) = -1 - (↑(s%2) : ℤ) := by simp only [gain]; omega
    have g3 : gain s (c,a) = 0 := by simp only [gain]; omega
    rw [g1,g2,g3]
    ring

/- s 为奇数时，区间的第一个长度要求净减一条边。 -/
lemma odd_less (hs : 5 ≤ s) (es : s%2 = 1) :
    target s (2 * (cheap s).card - 1) := by
  let a := s/2 - 1
  let b := s/2
  let c := s/2 + 1
  have ha : 0 < a := by omega
  have hab : a < b := by omega
  have hbc : b < c := by omega
  have hab' : (a,b) ∈ cheap s := cheap_mem.mpr (by dsimp; omega)
  have hac' : (a,c) ∈ (cheap s).erase (a,b) := by
    simp only [mem_erase,cheap_mem,ne_eq,Prod.mk.injEq]
    omega
  let U := ((cheap s).erase (a,b)).erase (a,c)
  have sub : U ⊆ cheap s := (erase_subset _ _).trans (erase_subset _ _)
  have h : ordered U := fun p hp => cheap_order _ p (sub hp)
  have root : ∀ i : ℕ, 1 < i → 2*i+1 < s → (1,i) ∈ U := by
    intro i hi hi'
    simp only [U,mem_erase,cheap_mem,ne_eq,Prod.mk.injEq]
    omega
  have star : ∀ p ∈ U, p.1 ≠ 1 → (1,p.1) ∈ U := by
    intro p hp ne
    have := cheap_mem.mp (sub hp)
    exact root _ (by omega) (by omega)
  have hit : a = 1 ∨ (1,a) ∈ U := by
    by_cases e : a = 1
    · exact .inl e
    exact .inr (root _ (by omega) (by omega))
  have ab : (a,b) ∉ U := by simp [U]
  have ac : (a,c) ∉ U := notMem_erase _ _
  have bc : (b,c) ∉ U := by
    intro hp
    have := (cheap_mem.mp (sub hp)).2.2
    dsimp at this
    omega
  obtain ⟨D,w,sz,wt⟩ := triangle s h star ha hab hbc hit ab bc ac
  have nonempty := card_pos.mpr (show ((cheap s).erase (a,b)).Nonempty from ⟨_,hac'⟩)
  rw [card_erase_of_mem hab'] at nonempty
  refine ⟨D,w,?_,?_⟩
  · unfold U at sz
    rw [card_erase_of_mem hac',card_erase_of_mem hab'] at sz
    omega
  · unfold U at wt
    rw [sum_erase_eq_sub hac',sum_erase_eq_sub hab'] at wt
    rw [wt,show (2 * (cheap s).card - 1)%2 = 1 by omega,es,Nat.cast_one,one_mul]
    unfold G
    have g1 : gain s (a,b) = 2 := by simp only [gain]; omega
    have g2 : gain s (b,c) = 0 := by simp only [gain]; omega
    have g3 : gain s (c,a) = 1 := by simp only [gain]; omega
    have g4 : gain s (a,c) = 1 := by simp only [gain]; omega
    rw [g1,g2,g3,g4]
    ring

lemma build {l : ℕ} (hs : 5 ≤ s)
    (lo : 2 * (cheap s).card ≤ l + s%2)
    (hi : l < 2 * (cheap (s+1)).card) : target s l := by
  rw [cheap_card] at hi
  by_cases small : l < 2 * (cheap s).card
  · rw [show l = 2 * (cheap s).card - 1 by omega]
    exact odd_less hs (by omega)
  let k := (l - 2 * (cheap s).card)/2
  have hk : k < (layer s).card := by omega
  by_cases ev : l%2 = 0
  · obtain ⟨V,hV,eq⟩ := chooseSubset hk.le
    rw [show l = 2 * (cheap s).card + 2 * V.card by omega]
    exact even_walk hs V hV
  · rw [show l = 2 * (cheap s).card + 2 * k + 1 by omega]
    exact odd_more hs k hk

/- 所构造的序列给出整数上界。对任意竞争序列，两倍的和至多能低一，
   故由整数性可得精确的最小值。 -/
lemma optimal {l : ℕ} (hs : 5 ≤ s) (hh : target s l) :
    ∃ t : ℕ, IsLeast (sums (l+1)) (t : ℚ) ∧
      2 * (t : ℤ) = (s : ℤ) * l - G s + 2 + ↑(l%2) * (2 + (↑(s%2) : ℤ)) := by
  obtain ⟨D,w,sz,wt⟩ := hh
  obtain ⟨v,hv,_,len,eq⟩ := w.pack s
  rw [sz,wt] at eq
  have best : 2 * ((1 :: v).sum : ℤ) =
      (s : ℤ) * l - G s + 2 + ↑(l%2) * (2 + (↑(s%2) : ℤ)) := by
    rw [eq]
    ring
  refine ⟨(1 :: v).sum, ⟨⟨1 :: v,by simp [len,sz],hv,rfl⟩,?_⟩,best⟩
  rintro _ ⟨u,hu,validU,rfl⟩
  cases u with
  | nil => simp at hu
  | cons x u =>
    obtain ⟨y,F,path,_,lenU,eqU⟩ := unpack s x u validU
    have size : F.card = l := by simpa [lenU] using hu
    have low := lower path hs
    rw [size] at eqU low
    have cmp : (1 :: v).sum ≤ (x :: u).sum := by omega
    exact_mod_cast cmp

lemma solve (n m : ℕ) (hn : 4 ≤ n)
    (hm : IsGreatest {t : ℕ | threshold t ≤ (n : ℚ) - 2} m) :
    IsLeast (sums n) (prediction n m) := by
  have hm1 : 1 ≤ m := by
    apply hm.2
    change threshold 1 ≤ (n : ℚ) - 2
    have : (4 : ℚ) ≤ n := by exact_mod_cast hn
    norm_num [threshold]
    linarith
  have lhs : threshold m ≤ (n : ℚ) - 2 := hm.1
  have rhs : (n : ℚ) - 2 < threshold (m+1) :=
    lt_of_not_ge fun h => (Nat.lt_succ_self m).not_ge (hm.2 h)
  rw [cutoff] at lhs rhs
  have lo : 2 * (cheap (m+4)).card + 1 ≤ n + m%2 := by
    exact_mod_cast (show 2 * ((cheap (m+4)).card : ℚ) + 1 ≤ (n : ℚ) + ↑(m%2) by
      linarith)
  have hi : n < 2 * (cheap (m+4+1)).card + 1 := by
    rw [show m+1+4 = m+4+1 by omega] at rhs
    exact_mod_cast (show (n : ℚ) < 2 * ((cheap (m+4+1)).card : ℚ) + 1 by
      linarith [show (0 : ℚ) ≤ ↑((m+1)%2) by positivity])
  have hs : 5 ≤ m+4 := by omega
  obtain ⟨t,hmin,eq⟩ := optimal hs (build (l := n-1) hs (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hmin
  have eqQ : 2 * (t : ℚ) = ((m+4 : ℕ) : ℚ) * ↑(n-1) - ↑(G (m+4)) + 2 +
      ↑((n-1)%2) * (2 + (↑((m+4)%2) : ℚ)) := by
    have cast := congrArg (Int.cast : ℤ → ℚ) eq
    push_cast at cast ⊢
    exact cast
  have par : (↑((n-1)%2) : ℚ) + ↑(n%2) = 1 := by
    exact_mod_cast (show (n-1)%2 + n%2 = 1 by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, eq_sub_of_add_eq par,
    show (m+4)%2 = m%2 by omega] at eqQ
  have hp : (t : ℚ) = prediction n m := by linarith [value n m]
  rw [← hp]
  exact hmin

end EdgeMin

theorem OMA.solution : type_of% @OMA.S_oeis_a282166_c2.main := by
  intro n hn m hm
  exact EdgeMin.solve n m hn hm

