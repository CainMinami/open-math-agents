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

section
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

lemma Walk.edges (w : Walk x y D) : (∀ p ∈ D, good p) ∧ 0 < x ∧ 0 < y := by
  induction w with
  | nil _ h => exact ⟨by simp,h,h⟩
  | step h _ _ ih => exact ⟨(forall_mem_insert _ _ _).mpr ⟨h,ih.1⟩, h.1, ih.2.2⟩

def represents (s x y : ℕ) (D : Finset E) (l : List ℕ) : Prop :=
  (pairs (x :: l)).toFinset = D ∧ l.length = D.card ∧
  2 * ((x :: l).sum : ℤ) = (s : ℤ) * D.card - (∑ p ∈ D, gain s p) + x + y

lemma unpack (s x : ℕ) (l : List ℕ) (h : valid (x :: l)) :
    ∃ y D, Walk x y D ∧ represents s x y D l := by
  induction l generalizing x with
  | nil =>
    exact ⟨x, ∅, .nil _ (h.1 x (by simp)), by simp [represents, pairs]; ring⟩
  | cons a l ih =>
    obtain ⟨hp, hn, hd⟩ := h
    have ⟨hx, hp⟩ := List.forall_mem_cons.mp hp
    have ⟨ne, hn⟩ := List.forall_mem_cons.mp hn
    have ⟨fr, hd⟩ := List.nodup_cons.mp hd
    obtain ⟨y,D,w,rfl,len,wt⟩ := ih a ⟨hp,hn,hd⟩
    have fr : (x,a) ∉ (pairs (a::l)).toFinset := mt List.mem_toFinset.mp fr
    refine ⟨y, _, .step ⟨hx, hp a (by simp), ne⟩ fr w, List.toFinset_cons, by simp [len,fr], ?_⟩
    simp [fr, gain] at wt ⊢
    linarith

lemma Walk.pack (w : Walk x y D) (s : ℕ) :
    ∃ l, valid (x :: l) ∧ represents s x y D l := by
  induction w with
  | nil x hx => exact ⟨[], by simp [valid, pairs, hx], by simp [represents,pairs]; ring⟩
  | @step x a y D hg fr _ ih =>
    obtain ⟨l,⟨hp, hn, hd⟩,rfl,len,wt⟩ := ih
    refine ⟨a :: l, ⟨List.forall_mem_cons.mpr ⟨hg.1,hp⟩, List.forall_mem_cons.mpr ⟨hg.2.2,hn⟩,
      List.nodup_cons.mpr ⟨mt List.mem_toFinset.mpr fr, hd⟩⟩, List.toFinset_cons, by simp [len,fr], ?_⟩
    simp [fr, gain] at wt ⊢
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
  | nil => simp at ha; simpa [ha]
  | @step x b y D hg hf rest ih =>
    by_cases e : x = a
    · subst a
      exact v.join (.step hg hf rest) h
    rw [disjoint_insert_right] at h
    rw [union_insert]
    exact .step hg (by simp [hf,h.1]) (ih h.2 <| .inr <| (ha.resolve_left e).imp fun t ht =>
      (mem_insert.mp ht).resolve_left fun he => e (congrArg Prod.fst he).symm)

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
  induction U using induction_on_max_value (Prod.fst : E → ℕ) with
  | empty => exact .nil 1 one_pos
  | insert p U hp top ih =>
    obtain ⟨a,b⟩ := p
    rw [ordered, forall_mem_insert] at h
    obtain ⟨⟨ha,lt⟩,h⟩ := h
    dsimp only at ha lt
    have w := ih h fun p pm ne =>
      (mem_insert.mp (star p (mem_insert_of_mem pm) ne)).resolve_left fun e => by
        have : 1 = a := congrArg Prod.fst e
        have : p.1 ≤ a := top p pm
        have := (h p pm).1
        omega
    have v : Walk a a {(a,b),(b,a)} :=
      .step ⟨ha,ha.trans lt,lt.ne⟩ (by simp [lt.ne])
        (.step ⟨ha.trans lt,ha,lt.ne'⟩ (by simp) (.nil a ha))
    have hn : (b,a) ∉ U := fun hm => lt.not_gt (h _ hm).2
    have dis : Disjoint ({(a,b),(b,a)} : Finset E) (both U) := by
      simp [mem_both,hp,hn]
    rw [show both (insert (a,b) U) = {(a,b),(b,a)} ∪ both U by
      simp [both, union_insert, insert_union, insert_comm]]
    exact w.splice v dis (or_iff_not_imp_left.mpr fun e => ⟨1, mem_both.mpr (.inr
      ((mem_insert.mp (star (a,b) (mem_insert_self _ _) (Ne.symm e))).resolve_left
        fun q => e (congrArg Prod.fst q)))⟩)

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
  exact ⟨by rintro ⟨k,h,rfl,rfl⟩; omega, fun h => ⟨i, by omega, rfl, by omega⟩⟩

lemma layer_card (s : ℕ) : (layer s).card = (s-1)/2 := by
  rw [layer, card_image_of_injective _ fun i j e => congrArg Prod.fst e, Nat.card_Icc]
  omega

lemma cheap_order (s : ℕ) : ordered (cheap s) :=
  fun _ hp => ⟨(cheap_mem.mp hp).1, (cheap_mem.mp hp).2.1⟩

lemma split_cheap (s : ℕ) : cheap (s+1) = cheap s ∪ layer s := by
  ext p
  rw [mem_union,cheap_mem,cheap_mem,layer_mem]
  omega

lemma separate (s : ℕ) : Disjoint (cheap s) (layer s) :=
  disjoint_left.mpr fun _ h k => (cheap_mem.mp h).2.2.ne (layer_mem.mp k).2.2

lemma cheap_card (s : ℕ) :
    (cheap (s+1)).card = (cheap s).card + (layer s).card := by
  rw [split_cheap, card_union_of_disjoint (separate s)]

lemma zero_layer (V : Finset E) (h : V ⊆ layer s) : ∑ p ∈ V, gain s p = 0 :=
  sum_eq_zero fun p hp => by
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
  rw [eq, sum_add_distrib, sum_const, nsmul_one, split_cheap,
    sum_union (separate s), zero_layer _ Subset.rfl]
  ring

lemma counts (m : ℕ) :
    4 * ((cheap (m+4)).card : ℤ) = ((m : ℤ) + 2)^2 - ↑(m%2) ∧
    12 * G (m+4) = 24 + 2*(m : ℤ)^3 + 15*(m : ℤ)^2 + 34*m - 3*↑(m%2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.add_right_comm m 1 4, G_step]
    have t : (↑((m+4-1)/2) : ℤ) * 2 = (m : ℤ) + 2 + ↑(m%2) := by omega
    have e : (↑((m+1)%2) : ℤ) = 1 - ↑(m%2) := by omega
    rw [cheap_card, layer_card, Nat.cast_add, e, Nat.cast_succ]
    constructor <;> linarith [ih.1,ih.2]

lemma minus_pow (m : ℕ) : (-1 : ℚ)^m = 1 - 2 * (↑(m%2) : ℚ) := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one m with e | e <;> norm_num [e]

lemma cutoff (m : ℕ) :
    threshold m = 2 * ((cheap (m+4)).card : ℚ) - 1 - ↑(m%2) := by
  have h : 4 * ((cheap (m+4)).card : ℚ) = ((m : ℚ) + 2)^2 - ↑(m%2) := by
    exact_mod_cast (counts m).1
  unfold threshold
  rw [minus_pow]
  linarith

/- 对于奇数条边，用分区内的边数校正按权重排序所得的下界。 -/
def side (s i : ℕ) : ℤ := if 2*i < s then 0 else 1

def internal (s : ℕ) (p : E) : ℤ := (1 + side s p.1 + side s p.2) % 2

lemma Walk.parity (w : Walk x y D) (s : ℕ) :
    (∑ p ∈ D, internal s p) % 2 = ((D.card : ℤ) + side s x + side s y) % 2 := by
  induction w with
  | nil => simp; omega
  | step _ fr _ ih =>
    rw [sum_insert fr, card_insert_of_notMem fr, Int.add_emod, ih, internal]
    dsimp only
    omega

lemma tilt (w : Walk x y D) (s : ℕ) (k : ℤ)
    (hk : -(1 + (↑(s%2) : ℤ)) ≤ k ∧ k ≤ 1 + ↑(s%2)) :
    (∑ p ∈ D, gain s p) + k * (∑ p ∈ D, internal s p) ≤
    G s + k * (2 * ∑ p ∈ cheap s, internal s p) := by
  have h : ∑ p ∈ D, (gain s p + k * internal s p) ≤
      ∑ p ∈ both (cheap s), (gain s p + k * internal s p) := by
    rw [← sum_inter_add_sum_sdiff D (both (cheap s))]
    refine (add_le_of_nonpos_right (sum_nonpos fun p hp => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun p hp _ => ?_)
    · have := w.edges.1 p (mem_sdiff.mp hp).1
      have := (mem_sdiff.mp hp).2
      simp only [mem_both,cheap_mem] at this
      unfold gain internal side good at *
      dsimp at *
      split_ifs <;> omega
    · simp only [mem_both,cheap_mem] at hp
      unfold gain internal side
      dsimp at *
      split_ifs <;> omega
  simpa only [G, sum_add_distrib, ← mul_sum, sum_both (cheap_order s) (gain s) fun _ => sub_right_comm _ _ _,
    sum_both (cheap_order s) (internal s) fun _ => by simp [internal,add_right_comm]] using h

lemma lower (w : Walk x y D) (hs : 4 ≤ s) :
    G s + x + y ≥ (∑ p ∈ D, gain s p) + 2 +
      (↑(D.card%2) : ℤ) * (2 + ↑(s%2)) - ↑(D.card%2) := by
  have pos := tilt w s (1 + ↑(s%2)) (by omega)
  have neg := tilt w s (-(1 + ↑(s%2))) (by omega)
  have par := w.parity s
  have := w.edges.2
  unfold side at par
  rcases Nat.mod_two_eq_zero_or_one D.card with e | e <;>
    rcases Nat.mod_two_eq_zero_or_one s with es | es <;>
    simp [e,es] at pos neg ⊢ <;> split_ifs at par <;> omega

def target (s l : ℕ) : Prop :=
  ∃ D, Walk 1 1 D ∧ D.card = l ∧
    (∑ p ∈ D, gain s p) = G s - ↑(l%2) * (2 + (↑(s%2) : ℤ))

/- 在双向遍历以外插入一个三角形，共增加三条有向边。 -/
lemma triangle (s a b c : ℕ) {l : ℕ} (h : ordered U)
    (low : ∀ p ∈ U, p.1 < b) (root : ∀ i, 1 < i → i < b → (1,i) ∈ U)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (ab : (a,b) ∉ U) (bc : (b,c) ∉ U) (ac : (a,c) ∉ U)
    (hl : l = 2 * U.card + 3)
    (hw : 2 * (∑ p ∈ U, gain s p) + gain s (a,b) + gain s (b,c) + gain s (c,a) =
      G s - ↑(l%2) * (2 + (↑(s%2) : ℤ))) : target s l := by
  have hac := hab.trans hbc
  have ba : (b,a) ∉ U := fun hm => hab.not_gt (h _ hm).2
  have cb : (c,b) ∉ U := fun hm => hbc.not_gt (h _ hm).2
  have ca : (c,a) ∉ U := fun hm => hac.not_gt (h _ hm).2
  have v : Walk a a {(a,b),(b,c),(c,a)} :=
    .step ⟨ha,ha.trans hab,hab.ne⟩ (by simp [hab.ne,hac.ne])
      (.step ⟨ha.trans hab,ha.trans hac,hbc.ne⟩ (by simp [hbc.ne])
        (.step ⟨ha.trans hac,ha,hac.ne'⟩ (by simp) (.nil _ ha)))
  have dis : Disjoint ({(a,b),(b,c),(c,a)} : Finset E) (both U) := by
    simp [mem_both, *]
  have T := tour U h fun p hp _ => root _ (by have := (h p hp).1; omega) (low p hp)
  refine ⟨_, T.splice v dis (or_iff_not_imp_left.mpr fun e =>
    ⟨1, mem_both.mpr (.inr (root a (by omega) hab))⟩), ?_, ?_⟩
  · rw [card_union_of_disjoint dis,size_both h,hl]
    simp [hab.ne,hbc.ne,hac.ne,add_comm]
  · rw [sum_union dis, sum_both h _ fun _ => sub_right_comm _ _ _, ← hw]
    simp [hab.ne,hbc.ne,hac.ne]
    ring

lemma even_walk (V : Finset E) (hv : V ⊆ layer s) :
    target s (2 * (cheap s).card + 2 * V.card) := by
  have dis := (separate s).mono_right hv
  have sub : cheap s ∪ V ⊆ cheap (s+1) := split_cheap s ▸ union_subset_union_right hv
  have h : ordered (cheap s ∪ V) := fun p hp => cheap_order _ p (sub hp)
  refine ⟨_, tour _ h fun p hp ne => ?_, ?_, ?_⟩
  · have := cheap_mem.mp (sub hp)
    exact mem_union_left _ (cheap_mem.mpr (by dsimp; omega))
  · rw [size_both h, card_union_of_disjoint dis, mul_add]
  · rw [sum_both h _ fun _ => sub_right_comm _ _ _, sum_union dis, zero_layer V hv]
    simp [G, Nat.add_mod]

/- 在已有的便宜边中删掉一对方向，改走三角形，净增一条边。
   三角形占用当前层的一条无向边，余下的任选 k 条。 -/
lemma odd_more (hs : 4 ≤ s) (k : ℕ) (hk : k < (layer s).card) :
    target s (2 * (cheap s).card + 2 * k + 1) := by
  let a := s/2 - 1
  let b := a+1+s%2
  let c := b+1
  have hab' : (a,b) ∈ cheap s := cheap_mem.mpr (by dsimp; omega)
  have hac' : (a,c) ∈ layer s := layer_mem.mpr (by dsimp; omega)
  obtain ⟨V, hv, vk⟩ := exists_subset_card_eq
    (s := (layer s).erase (a,c)) (n := k) (by rw [card_erase_of_mem hac']; omega)
  have vl : V ⊆ layer s := hv.trans (erase_subset _ _)
  have sub : (cheap s).erase (a,b) ∪ V ⊆ cheap (s+1) :=
    split_cheap s ▸ union_subset_union (erase_subset _ _) vl
  have dis := ((separate s).mono_left (erase_subset (a,b) _)).mono_right vl
  refine triangle (U := (cheap s).erase (a,b) ∪ V) s a b c
    (fun p hp => cheap_order _ p (sub hp)) (fun p hp => ?_) (fun i _ _ => ?_)
    (by omega) (by omega) (by omega) (fun hp => ?_) (fun hp => ?_) (fun hp => ?_) ?_ ?_
  · have := cheap_mem.mp (sub hp)
    omega
  · apply mem_union_left
    simp only [mem_erase,cheap_mem,ne_eq,Prod.mk.injEq]
    omega
  · have := (layer_mem.mp (vl ((mem_union.mp hp).resolve_left (notMem_erase _ _)))).2.2
    dsimp at this
    omega
  · have := (cheap_mem.mp (sub hp)).2.2
    dsimp at this
    omega
  · rcases mem_union.mp hp with hm | hm
    · exact disjoint_left.mp (separate s) (mem_erase.mp hm).2 hac'
    · exact (mem_erase.mp (hv hm)).1 rfl
  · rw [card_union_of_disjoint dis, card_erase_of_mem hab',vk]
    have := card_pos.mpr ⟨_,hab'⟩
    omega
  · rw [show (2 * (cheap s).card + 2 * k + 1)%2 = 1 by omega, Nat.cast_one, sum_union dis,
      zero_layer _ vl, sum_erase_eq_sub hab', G]
    have : gain s (b,c) + gain s (c,a) = gain s (a,b) - 2 - ↑(s%2) := by
      simp only [gain]
      omega
    linarith

/- s 为奇数时，区间的第一个长度要求净减一条边。 -/
lemma odd_less (hs : 4 ≤ s) (es : s%2 = 1) :
    target s (2 * (cheap s).card - 1) := by
  let a := s/2 - 1
  let b := s/2
  let c := s/2 + 1
  have hab' : (a,b) ∈ cheap s := cheap_mem.mpr (by dsimp; omega)
  have hac' : (a,c) ∈ (cheap s).erase (a,b) := by
    simp only [mem_erase,cheap_mem,ne_eq,Prod.mk.injEq]
    omega
  have sub : ((cheap s).erase (a,b)).erase (a,c) ⊆ cheap s :=
    (erase_subset _ _).trans (erase_subset _ _)
  have ne := card_pos.mpr ⟨_,hac'⟩
  rw [card_erase_of_mem hab'] at ne
  refine triangle (U := ((cheap s).erase (a,b)).erase (a,c)) s a b c
    (fun p hp => cheap_order _ p (sub hp)) (fun p hp => ?_) (fun i _ _ => ?_)
    (by omega) (by omega) (by omega) (by simp) (fun hp => ?_) (notMem_erase _ _) ?_ ?_
  · have := cheap_mem.mp (sub hp)
    omega
  · simp only [mem_erase,cheap_mem,ne_eq,Prod.mk.injEq]
    omega
  · have := (cheap_mem.mp (sub hp)).2.2
    dsimp at this
    omega
  · rw [card_erase_of_mem hac',card_erase_of_mem hab']
    omega
  · rw [show (2 * (cheap s).card - 1)%2 = 1 by omega, es, Nat.cast_one, sum_erase_eq_sub hac',
      sum_erase_eq_sub hab', G]
    have : gain s (b,c) + gain s (c,a) = gain s (a,b) + 2 * gain s (a,c) - 3 := by
      simp only [gain]
      omega
    linarith

lemma build {l : ℕ} (hs : 4 ≤ s)
    (lo : 2 * (cheap s).card ≤ l + s%2)
    (hi : l < 2 * (cheap (s+1)).card) : target s l := by
  rw [cheap_card] at hi
  by_cases small : l < 2 * (cheap s).card
  · rw [show l = 2 * (cheap s).card - 1 by omega]
    exact odd_less hs (by omega)
  let k := (l - 2 * (cheap s).card)/2
  have hk : k < (layer s).card := by omega
  by_cases ev : l%2 = 0
  · obtain ⟨V,hV,eq⟩ := exists_subset_card_eq hk.le
    rw [show l = 2 * (cheap s).card + 2 * V.card by omega]
    exact even_walk V hV
  · rw [show l = 2 * (cheap s).card + 2 * k + 1 by omega]
    exact odd_more hs k hk

end EdgeMin

/- 所构造的序列给出整数上界。对任意竞争序列，两倍的和至多能低一，
   故由整数性可得精确的最小值。 -/
theorem OMA.solution : type_of% @OMA.S_oeis_a282166_c2.main := by
  intro n hn m hm
  obtain ⟨l, rfl⟩ : ∃ l, n = l+1 := ⟨n-1, by omega⟩
  have lhs : threshold m ≤ ((l+1 : ℕ) : ℚ) - 2 := hm.1
  have rhs : ((l+1 : ℕ) : ℚ) - 2 < threshold (m+1) :=
    lt_of_not_ge fun h => (Nat.lt_succ_self m).not_ge (hm.2 h)
  rw [EdgeMin.cutoff] at lhs rhs
  push_cast at lhs rhs
  have lo : 2 * (EdgeMin.cheap (m+4)).card ≤ l + m%2 := by
    exact_mod_cast (show 2 * ((EdgeMin.cheap (m+4)).card : ℚ) ≤ l + ↑(m%2) by linarith)
  have hi : l < 2 * (EdgeMin.cheap (m+1+4)).card := by
    exact_mod_cast (show (l : ℚ) < 2 * ((EdgeMin.cheap (m+1+4)).card : ℚ) by
      linarith [Nat.cast_nonneg (α := ℚ) ((m+1)%2)])
  have hs : 4 ≤ m+4 := by omega
  obtain ⟨D,w,sz,wt⟩ := EdgeMin.build (l := l) hs (by omega) hi
  obtain ⟨v,hv,_,len,eq⟩ := w.pack (m+4)
  rw [sz,wt] at eq
  have hp : ((1 :: v).sum : ℚ) = prediction (l+1) m := by
    have h1 := congrArg (Int.cast : ℤ → ℚ) eq
    have h2 := congrArg (Int.cast : ℤ → ℚ) (EdgeMin.counts m).2
    generalize (1 :: v).sum = t at h1 ⊢
    rw [show (m+4)%2 = m%2 by omega] at h1
    rw [prediction, pow_succ (-1 : ℚ), EdgeMin.minus_pow]
    generalize l%2 = q at h1 ⊢
    generalize m%2 = r at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    linarith
  rw [← hp]
  refine ⟨⟨1 :: v, by simp [len,sz], hv, rfl⟩, ?_⟩
  rintro _ ⟨u,hu,validU,rfl⟩
  cases u with
  | nil => simp at hu
  | cons x u =>
    obtain ⟨y,F,path,_,lenU,eqU⟩ := EdgeMin.unpack (m+4) x u validU
    have low := EdgeMin.lower path hs
    have size : F.card = l := by simp [← lenU] at hu ⊢; omega
    rw [size] at eqU low
    exact_mod_cast (show (1 :: v).sum ≤ (x :: u).sum by omega)

end
