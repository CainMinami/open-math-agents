import OMAStatements.S_mo_444246_c2

open OMA.S_mo_444246_c2
open List
open scoped Classical

namespace Cataland

@[simp] private lemma mem_orders {v w : List ℕ} :
    v ∈ orders w ↔ v.Perm w := by simp [orders, List.mem_permutations]

private def ht (f : ℕ → ℤ) (w : List ℕ) := (w.map f).sum

@[simp] private lemma ht_nil (f : ℕ → ℤ) : ht f [] = 0 := rfl

@[simp] private lemma ht_cons (f : ℕ → ℤ) (j : ℕ) (w : List ℕ) :
    ht f (j :: w) = f j + ht f w := by simp [ht]

@[simp] private lemma ht_app (f : ℕ → ℤ) (v w : List ℕ) :
    ht f (v ++ w) = ht f v + ht f w := by simp [ht]

private def Good (f : ℕ → ℤ) (w : List ℕ) :=
  ∀ i : ℕ, 0 < i → i ≤ w.length → 0 < ht f (w.take i)

-- 在前缀和最后一次达到最小值处切开。
private lemma cut_exists (f : ℕ → ℤ) (w : List ℕ) (hw : ht f w = 1) :
    ∃ i < w.length, Good f (w.rotate i) := by
  let H := fun i => ht f (w.take i)
  let S := Finset.range (w.length + 1)
  obtain ⟨t, htS, htmin⟩ := Finset.exists_min_image S H
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  let T := S.filter (fun i => H i = H t)
  have hT : T.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨htS, rfl⟩⟩
  let i := T.max' hT
  have hi := Finset.mem_filter.mp (T.max'_mem hT)
  have hil : i ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.mp hi.1)
  have low (j : ℕ) (hj : j ≤ w.length) : H i ≤ H j :=
    hi.2.trans_le (htmin j (Finset.mem_range.mpr (by omega)))
  have il : i < w.length := by
    have h := low 0 (Nat.zero_le _)
    by_contra! hh
    rw [show i = w.length by omega] at h
    simp [H, hw] at h
  refine ⟨i, il, ?_⟩
  intro j hj hjl
  rw [length_rotate] at hjl
  rw [rotate_eq_drop_append_take il.le]
  by_cases h : j ≤ (w.drop i).length
  · rw [take_append_of_le_length h]
    rw [length_drop] at h
    have hs : H i < H (i+j) := by
      apply lt_of_le_of_ne (low _ (by omega))
      intro he
      have mem : i+j ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), he.symm.trans hi.2⟩
      have : i+j ≤ i := Finset.le_max' T _ mem
      omega
    unfold H at hs
    rw [take_add, ht_app] at hs
    omega
  · rw [take_append, take_of_length_le (by omega), ht_app, take_take, length_drop,
        min_eq_left (by omega)]
    have hd : ht f (w.take i) + ht f (w.drop i) = 1 := by
      rw [← ht_app, take_append_drop, hw]
    have hlow := low (j - (w.length - i)) (by omega)
    unfold H at hlow
    omega

private lemma no_second (f : ℕ → ℤ) (w : List ℕ) (hw : ht f w = 1)
    (hg : Good f w) (k : ℕ) (hk : 0 < k) (hl : k < w.length)
    (hr : Good f (w.rotate k)) : False := by
  have h := hr (w.drop k).length (by simp; omega) (by simp)
  rw [rotate_eq_drop_append_take hl.le, take_append_of_le_length le_rfl,
    take_length] at h
  have ha := hg k hk hl.le
  have hd : ht f (w.take k) + ht f (w.drop k) = 1 := by
    rw [← ht_app, take_append_drop, hw]
  omega

private lemma cut_unique (f : ℕ → ℤ) (w : List ℕ) (hw : ht f w = 1)
    (i j : ℕ) (hi : i < w.length) (hj : j < w.length)
    (gi : Good f (w.rotate i)) (gj : Good f (w.rotate j)) : i = j := by
  have aux (a b : ℕ) (hab : a < b) (hb : b < w.length)
      (ga : Good f (w.rotate a)) (gb : Good f (w.rotate b)) : False := by
    have hs : ht f (w.rotate a) = 1 := ((rotate_perm w a).map f).sum_eq.trans hw
    apply no_second f _ hs ga (b-a) (by omega) (by rw [length_rotate]; omega)
    rwa [rotate_rotate, Nat.add_sub_of_le hab.le]
  exact le_antisymm (le_of_not_gt fun h => aux j i h hi gj gi)
    (le_of_not_gt fun h => aux i j h hj gi gj)

-- 对所有不同排列求和。按旋转位置先求和或后求和得到两种计数。
private lemma rotate_count (w : List ℕ) (P : List ℕ → Prop) [DecidablePred P]
    (c : ℕ) (h : ∀ v : List ℕ, v.Perm w →
      ∑ i ∈ Finset.range v.length, (if P (v.rotate i) then 1 else 0 : ℕ) = c) :
    w.length * ((orders w).filter P).card = (orders w).card * c := by
  calc
    _ = ∑ _i ∈ Finset.range w.length, ((orders w).filter P).card := by simp
    _ = ∑ i ∈ Finset.range w.length, ∑ v ∈ orders w,
        (if P (v.rotate i) then 1 else 0 : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter]
      symm
      apply Finset.sum_bij (fun v _ => v.rotate i)
      · intro v hv
        exact mem_orders.mpr ((rotate_perm v i).trans (mem_orders.mp hv))
      · exact fun _ _ _ _ h' => rotate_injective i h'
      · intro v hv
        refine ⟨v.rotate (v.length - i % v.length),
          mem_orders.mpr ((rotate_perm v _).trans (mem_orders.mp hv)), ?_⟩
        exact rotate_eq_iff.mpr rfl
      · intros; rfl
    _ = _ := by
      rw [Finset.sum_comm]
      trans ∑ _v ∈ orders w, c
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hp := mem_orders.mp hv
        rw [← hp.length_eq]
        exact h v hp
      simp

private lemma cycle_count (f : ℕ → ℤ) (w : List ℕ) (hw : ht f w = 1) :
    w.length * ((orders w).filter (Good f)).card = (orders w).card := by
  refine (rotate_count w (Good f) 1 ?_).trans (mul_one _)
  intro v hv
  have hs : ht f v = 1 := (hv.map f).sum_eq.trans hw
  obtain ⟨i, hi, gi⟩ := cut_exists f v hs
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp [gi]
  intro j hj ne
  exact if_neg fun gj => ne (cut_unique f v hs j i (Finset.mem_range.mp hj) hi gj gi)

private lemma zero_count (v : List ℕ) :
    ∑ i ∈ Finset.range v.length, (if (v.rotate i).head? = some 0 then 1 else 0 : ℕ) =
      v.count 0 := by
  trans ∑ i ∈ Finset.range v.length, (if v[i]? = some 0 then 1 else 0 : ℕ)
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [head?_rotate (Finset.mem_range.mp hi)]
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [length_cons, Finset.sum_range_succ']
    simp only [getElem?_cons_succ, ih, getElem?_cons_zero, Option.some.injEq, count_cons]
    by_cases h : a = 0
    · subst a; simp
    · simp [h]

private lemma insert_zero (v : List ℕ) :
    (v.length + 1) * (orders v).card = (orders (0 :: v)).card * (v.count 0 + 1) := by
  have h := rotate_count (0 :: v) (fun w => w.head? = some 0) (v.count 0 + 1) (by
    intro w hw
    rw [zero_count, hw.count_eq]
    simp)
  have he : ((orders (0 :: v)).filter fun w => w.head? = some 0) =
      (orders v).image (List.cons 0) := by
    ext w
    cases w with
    | nil => simp
    | cons a w =>
      by_cases ha : a = 0
      · subst a; simp [perm_cons]
      · simp [ha, Ne.symm ha]
  rw [he, Finset.card_image_of_injective _ (fun _ _ h' => (List.cons.inj h').2)] at h
  exact h

private lemma padded_orders (p : List ℕ) (hp : 0 ∉ p) (z : ℕ) :
    (orders (replicate z 0 ++ p)).card = (z+p.length).choose z * (orders p).card := by
  induction z with
  | zero => simp
  | succ z ih =>
    have h := insert_zero (replicate z 0 ++ p)
    rw [ih, length_append, length_replicate, count_append, count_replicate_self,
      count_eq_zero_of_not_mem hp, add_zero] at h
    rw [replicate_succ, cons_append]
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos z)
    rw [← h, Nat.succ_add, ← mul_assoc, Nat.add_one_mul_choose_eq]
    simp only [Nat.succ_eq_add_one]
    ring

private def step (m j : ℕ) : ℤ := (slots m j : ℤ) - 1

@[simp] private lemma step_zero (m : ℕ) : step m 0 = -1 := by simp [step, slots]

private lemma step_pos (m j : ℕ) (hj : j ≠ 0) :
    step m j = (↑(m*j) : ℤ) := by simp [step, slots, hj]

-- 读完任意前缀时剩下的边位数，等于开始时的数目加上前缀和。
private lemma fill_iff (m s : ℕ) (w : List ℕ) :
    fill m s (w ++ [0]) ↔
    (s : ℤ) + ht (step m) w = 1 ∧
    ∀ i ≤ w.length, 0 < (s : ℤ) + ht (step m) (w.take i) := by
  induction w generalizing s with
  | nil =>
    simp [fill, slots]
    omega
  | cons j w ih =>
    rw [cons_append, fill, ih, ht_cons, length_cons]
    have sub (h : 0 < s) : (↑(s-1+slots m j) : ℤ) = s + step m j := by
      unfold step; omega
    constructor
    · rintro ⟨hs, h, g⟩
      rw [sub hs] at h g
      refine ⟨by omega, ?_⟩
      rintro (_ | i) hi
      · simpa using hs
      · rw [take_succ_cons, ht_cons]
        have := g i (by omega)
        omega
    · rintro ⟨h, g⟩
      have hs : 0 < s := by simpa using g 0 (Nat.zero_le _)
      refine ⟨hs, ?_⟩
      rw [sub hs]
      refine ⟨by omega, fun i hi => ?_⟩
      have := g (i+1) (by omega)
      rw [take_succ_cons, ht_cons] at this
      omega

private lemma face_iff (m : ℕ) (w : List ℕ) (hw : ht (step m) w = 1) :
    face m w ↔ Good (step m) w := by
  cases w with
  | nil => simp at hw
  | cons j w =>
    rw [ht_cons] at hw
    rw [face, fill_iff]
    constructor
    · rintro ⟨hj, _, hs⟩ (_ | i) hi hl
      · omega
      rw [take_succ_cons, ht_cons, step_pos _ _ hj.ne']
      exact hs i (by simp at hl; omega)
    · intro h
      have hj : 0 < j := by
        by_contra! hh
        have := h 1 (by omega) (by simp)
        simp [show j = 0 by omega] at this
      rw [step_pos _ _ hj.ne'] at hw
      refine ⟨hj, hw, fun i hi => ?_⟩
      have := h (i+1) (by omega) (by simpa using hi)
      rwa [take_succ_cons, ht_cons, step_pos _ _ hj.ne'] at this

private lemma step_sum (m : ℕ) (p : List ℕ) (hp : 0 ∉ p) :
    ht (step m) p = (↑(m*p.sum) : ℤ) := by
  induction p with
  | nil => simp
  | cons j p ih =>
    simp only [mem_cons, not_or] at hp
    rw [ht_cons, step_pos _ _ (Ne.symm hp.1), ih hp.2, sum_cons, mul_add, Nat.cast_add]

private lemma ht_rep (f : ℕ → ℤ) (k a : ℕ) :
    ht f (replicate k a) = k * f a := by
  simp [ht, sum_replicate]

private lemma total (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (p : List ℕ) (hs : p.sum = n) (hp : 0 ∉ p) :
    ht (step m) (replicate (m*n-1) 0 ++ p) = 1 := by
  rw [ht_app, ht_rep, step_zero, step_sum _ _ hp, hs, mul_neg_one]
  have := Nat.mul_pos hm hn
  omega

private lemma face_count (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (p : List ℕ) (hs : p.sum = n) (hp : 0 ∉ p) :
    p.length * (faces m n p).card =
      (m*n+p.length-2).choose (p.length-1) * (orders p).card := by
  let w := replicate (m*n-1) 0 ++ p
  have hw := total m n hm hn p hs hp
  have hf : faces m n p = (orders w).filter (Good (step m)) := by
    refine Finset.filter_congr fun v hv => face_iff _ _ ?_
    exact ((mem_orders.mp hv).map (step m)).sum_eq.trans hw
  have hc := cycle_count _ w hw
  rw [← hf] at hc
  unfold w at hc
  rw [length_append, length_replicate, padded_orders _ hp, ← Nat.choose_symm
    (Nat.le_add_right (m*n-1) p.length), Nat.add_sub_cancel_left] at hc
  have hmn := Nat.mul_pos hm hn
  have hk : 0 < p.length := by
    by_contra! he
    have he' : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [he'] at hs
    omega
  let d := m*n+p.length-2
  have hd : d+1 = m*n-1+p.length := by unfold d; omega
  have hb : (m*n-1+p.length) * d.choose (p.length-1) =
      (m*n-1+p.length).choose p.length * p.length := by
    have he := Nat.add_one_mul_choose_eq d (p.length-1)
    rwa [hd, Nat.sub_add_cancel hk] at he
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m*n-1+p.length by omega)
  change _ = _ * (d.choose _ * _)
  rw [mul_left_comm _ p.length, hc, ← mul_assoc (m*n-1+p.length), hb]
  ring

private lemma diag_sum (n : ℕ) : (replicate n 1).sum = n := by simp [sum_replicate]

private lemma diag_nonzero (n : ℕ) : 0 ∉ replicate n 1 := by simp

private lemma diagonal (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    n * (faces m n (replicate n 1)).card = (m*n+n-2).choose (n-1) := by
  have hd : orders (replicate n 1) = {replicate n 1} := by
    ext; simp [perm_replicate]
  simpa [hd] using face_count m n hm hn _ (diag_sum n) (diag_nonzero n)

private lemma coefficient (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (p : List ℕ) (hs : p.sum = n) (hp : 0 ∉ p) :
    narayana m n p = (-1 : ℚ) ^ (p.length - 1) * (faces m n p).card := by
  have hk : p.length ≠ 0 := by
    intro h
    simp [List.eq_nil_of_length_eq_zero h] at hs
    omega
  have hc : (p.length : ℚ) * (faces m n p).card =
      ((m*n+p.length-2).choose (p.length-1) : ℚ) * (orders p).card := by
    exact_mod_cast face_count m n hm hn p hs hp
  unfold narayana
  apply (div_eq_iff (by exact_mod_cast hk : (p.length : ℚ) ≠ 0)).mpr
  rw [mul_assoc, ← hc]
  ring

-- 极大面的连续扇区。一个长度 j 的扇区展开 j 个区域，再消费一条外边。
private def block (m j : ℕ) : ℤ := (m : ℤ) * j - 1

private lemma block_sum (m : ℕ) (b : List ℕ) :
    ht (block m) b = (m : ℤ) * b.sum - b.length := by
  induction b with
  | nil => simp
  | cons j b ih =>
    rw [ht_cons, ih, sum_cons, length_cons]
    push_cast
    unfold block
    ring

private lemma fan_cons (j : ℕ) (v : List ℕ) :
    fanWord (j :: v) = (replicate j 1 ++ [0]) ++ fanWord v := by simp [fanWord]

private lemma one_step (m : ℕ) : step m 1 = m := by
  simp [step_pos m 1 one_ne_zero]

private lemma block_ht (m j : ℕ) :
    ht (step m) (replicate j 1 ++ [0]) = block m j := by
  rw [ht_app, ht_rep, one_step, ht_cons, step_zero, ht_nil]
  unfold block
  ring

private def above (f : ℕ → ℤ) (s : ℤ) (w : List ℕ) :=
  ∀ i : ℕ, 0 < i → i ≤ w.length → 0 < s + ht f (w.take i)

private lemma above_app (f : ℕ → ℤ) (s : ℤ) (u v : List ℕ) :
    above f s (u ++ v) ↔ above f s u ∧ above f (s + ht f u) v := by
  constructor
  · intro h
    constructor
    · intro i hi hl
      have := h i hi (by rw [length_append]; omega)
      rwa [take_append_of_le_length hl] at this
    · intro i hi hl
      have := h (u.length + i) (by omega) (by rw [length_append]; omega)
      rwa [take_length_add_append, ht_app, ← add_assoc] at this
  · rintro ⟨h, g⟩ i hi hl
    rw [length_append] at hl
    by_cases he : i ≤ u.length
    · rw [take_append_of_le_length he]
      exact h i hi he
    rw [take_append, take_of_length_le (by omega), ht_app, ← add_assoc]
    exact g _ (by omega) (by omega)

private lemma above_single (f : ℕ → ℤ) (s : ℤ) (j : ℕ) :
    above f s [j] ↔ 0 < s + f j := by
  constructor
  · intro h; simpa using h 1 (by omega) (by simp)
  intro h i hi hl
  rw [take_of_length_le (by simp; omega)]
  simpa using h

private lemma above_block (m : ℕ) (hm : 0 < m) (s : ℤ) (hs : 0 ≤ s) (j : ℕ) :
    above (step m) s (replicate j 1 ++ [0]) ↔ 0 < s + block m j := by
  rw [above_app, above_single, ht_rep, one_step, step_zero]
  have he : s + ↑j * ↑m + (-1 : ℤ) = s + block m j := by unfold block; ring
  rw [he, and_iff_right_iff_imp]
  intro _ i hi hl
  rw [length_replicate] at hl
  rw [take_replicate, min_eq_left hl, ht_rep, one_step]
  positivity

private lemma fan_above (m : ℕ) (hm : 0 < m) (b : List ℕ) (s : ℤ) (hs : 0 ≤ s) :
    above (step m) s (fanWord b) ↔ above (block m) s b := by
  induction b generalizing s with
  | nil => simp [fanWord, above]
  | cons j b ih =>
    rw [fan_cons, above_app, above_block m hm s hs, block_ht]
    conv_rhs => rw [show j :: b = [j] ++ b by rfl, above_app, above_single, ht_cons,
      ht_nil, add_zero]
    exact and_congr_right fun h => ih _ h.le

private lemma fan_good (m : ℕ) (hm : 0 < m) (b : List ℕ) :
    Good (step m) (fanWord b) ↔ Good (block m) b := by
  simpa [above, Good] using fan_above m hm b 0 le_rfl

private lemma fan_perm (b : List ℕ) :
    (fanWord b).Perm (replicate b.length 0 ++ replicate b.sum 1) := by
  induction b with
  | nil => simp [fanWord]
  | cons j b ih =>
    rw [fan_cons, length_cons, sum_cons, replicate_add j, replicate_succ, append_assoc,
      singleton_append, cons_append]
    apply ((ih.cons 0).append_left (replicate j 1)).trans
    have h : (replicate j 1 ++ 0 :: replicate b.length 0).Perm
        (0 :: replicate b.length 0 ++ replicate j 1) := perm_append_comm
    simpa only [append_assoc, cons_append] using h.append_right (replicate b.sum 1)

private lemma head_block (a b : ℕ) (u v : List ℕ)
    (h : replicate a 1 ++ 0 :: u = replicate b 1 ++ 0 :: v) : a = b ∧ u = v := by
  induction a generalizing b with
  | zero => cases b <;> simp_all [replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [replicate_succ] at h
    | succ b =>
      rw [replicate_succ, replicate_succ, cons_append, cons_append] at h
      obtain ⟨rfl, rfl⟩ := ih b (List.cons.inj h).2
      exact ⟨rfl, rfl⟩

private lemma fan_inj : Function.Injective fanWord := by
  intro b c
  induction b generalizing c with
  | nil =>
    cases c <;> simp [fanWord]
  | cons a b ih =>
    cases c with
    | nil => simp [fanWord]
    | cons d c =>
      intro h
      rw [fan_cons, fan_cons, append_assoc, append_assoc, singleton_append, singleton_append] at h
      obtain ⟨rfl, he⟩ := head_block _ _ _ _ h
      rw [ih he]

private lemma family_count (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (b : List ℕ) (hl : b.length = m*n-1) (hs : b.sum = n) :
    (m*n-1) * (family m n b).card = (orders b).card := by
  have hb : ht (block m) b = 1 := by
    rw [block_sum, hs, hl, ← Nat.cast_mul]
    have := Nat.mul_pos hm hn
    omega
  have he : family m n b = ((orders b).filter (Good (block m))).image fanWord := by
    ext w
    simp only [family, faces, Finset.mem_filter, Finset.mem_image, mem_orders]
    constructor
    · rintro ⟨⟨hw, hf⟩, v, hv, rfl⟩
      have ht' := (hw.map (step m)).sum_eq.trans
        (total m n hm hn _ (diag_sum n) (diag_nonzero n))
      exact ⟨v, ⟨hv, (fan_good m hm _).mp ((face_iff m _ ht').mp hf)⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hg⟩, rfl⟩
      have hp := fan_perm v
      rw [hv.length_eq, hv.sum_eq, hl, hs] at hp
      have ht' := (hp.map (step m)).sum_eq.trans
        (total m n hm hn _ (diag_sum n) (diag_nonzero n))
      exact ⟨⟨hp, (face_iff m _ ht').mpr ((fan_good m hm _).mpr hg)⟩, v, hv, rfl⟩
  rw [he, Finset.card_image_of_injective _ fan_inj, ← hl]
  exact cycle_count _ b hb

private lemma encode_fans (v : List ℕ) (hv : ∀ i ∈ v, i = 0 ∨ i = 1) :
    ∃ j b, fanWord (j :: b) = v ++ [0] := by
  induction v with
  | nil => exact ⟨0, [], rfl⟩
  | cons a v ih =>
    obtain ⟨j, b, he⟩ := ih (fun i hi => hv i (mem_cons_of_mem _ hi))
    rcases hv a (by simp) with rfl | rfl
    · refine ⟨0, j :: b, ?_⟩
      rw [fan_cons 0, he]
      rfl
    · refine ⟨j+1, b, ?_⟩
      rw [fan_cons] at he
      rw [fan_cons, replicate_succ, cons_append, cons_append, he]
      rfl

private lemma cover (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hl : 1 < m*n)
    (w : List ℕ) (hw : w ∈ faces m n (replicate n 1)) :
    ∃ b, b.length = m*n-1 ∧ b.sum = n ∧ w ∈ family m n b := by
  have ⟨hp, hf⟩ := Finset.mem_filter.mp hw
  have h := mem_orders.mp hp
  have ht' : ht (step m) w = 1 := (h.map (step m)).sum_eq.trans
    (total m n hm hn _ (diag_sum n) (diag_nonzero n))
  have hg := (face_iff m w ht').mp hf
  have hlen := h.length_eq
  rw [length_append, length_replicate, length_replicate] at hlen
  obtain he | ⟨v, a, he⟩ := eq_nil_or_concat w
  · simp [he] at hlen
    omega
  rw [concat_eq_append] at he
  subst w
  rw [length_append, length_singleton] at hlen
  have hv := hg v.length (by omega) (by simp)
  rw [take_append_of_le_length le_rfl, take_length] at hv
  have ha : a = 0 := by
    by_contra hnz
    have hma := Nat.mul_pos hm (Nat.pos_of_ne_zero hnz)
    rw [ht_app, ht_cons, ht_nil, step_pos m a hnz] at ht'
    omega
  subst a
  obtain ⟨j, b, hb⟩ := encode_fans v (by
    intro i hi
    have hi' := h.mem_iff.mp (mem_append_left [0] hi)
    rcases mem_append.mp hi' with hz | ho
    · exact Or.inl (eq_of_mem_replicate hz)
    · exact Or.inr (eq_of_mem_replicate ho))
  rw [← hb] at h
  have hperm := (fan_perm (j :: b)).symm.trans h
  have hs := hperm.sum_eq
  simp only [sum_append, sum_replicate, smul_eq_mul, mul_zero, mul_one, zero_add] at hs
  have hc := hperm.length_eq
  simp only [length_append, length_replicate, hs] at hc
  refine ⟨j :: b, Nat.add_right_cancel hc, hs, Finset.mem_filter.mpr ⟨hw, ?_⟩⟩
  exact ⟨j :: b, mem_orders.mpr (Perm.refl _), hb⟩

private lemma unique_family (m n : ℕ) (w b c : List ℕ)
    (hb : w ∈ family m n b) (hc : w ∈ family m n c) : b.Perm c := by
  obtain ⟨v, hv, hvw⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨u, hu, huw⟩ := (Finset.mem_filter.mp hc).2
  have : v = u := fan_inj (hvw.trans huw.symm)
  subst u
  exact (mem_orders.mp hv).symm.trans (mem_orders.mp hu)

-- 边界长度既是外边的个数，也是原边位数加上所有区域贡献的增量。
private lemma stats {m x y s : ℕ} {w : List ℕ} {D : List Chord}
    (h : Plot m x y s w D) :
    y = x+s+m*w.sum ∧ y = x+w.count 0 ∧ w.length = w.count 0+D.length ∧
    (s = 0 → y = x) := by
  induction h with
  | done => simp
  | side h ih =>
    simp only [sum_cons, zero_add, count_cons_self, length_cons]
    omega
  | @cut x z y s j u v A B hj hu hv ih ig =>
    simp only [sum_cons, sum_append, mul_add, count_cons, count_append,
      length_append, length_cons, beq_eq_false_iff_ne.mpr hj.ne', Bool.false_eq_true, ↓reduceIte]
    omega

private lemma bounds {m x y s : ℕ} {w : List ℕ} {D : List Chord}
    (hm : 0 < m) (h : Plot m x y s w D) :
    diagram m x y D ∧ ((x,y) ∈ D → s = 1) := by
  induction h with
  | done => simp [diagram]
  | @side x y s v B h ih =>
    have hb := ih.1.1
    refine ⟨⟨fun d hd => ⟨by have := (hb d hd).1; omega, (hb d hd).2⟩, ih.1.2⟩, ?_⟩
    intro he
    have := (hb _ he).1
    simp at this
  | @cut x z y s j u v A B hj hu hv ih ig =>
    have hz := (stats hu).1
    have hy := (stats hv).1
    have hpos := Nat.mul_pos hm hj
    have hxz : x < z := by omega
    have hzy : z ≤ y := by omega
    have no : (x,z) ∉ A := fun he => by have := ih.2 he; omega
    have ha := ih.1.1
    have hb := ig.1.1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro d hd
      rcases mem_cons.mp hd with rfl | hd
      · exact ⟨le_rfl, hzy, j+u.sum, by omega, by simp only [mul_add]; omega⟩
      rcases mem_append.mp hd with hed | hed
      · obtain ⟨hl, hr, hk⟩ := ha d hed
        exact ⟨hl, hr.trans hzy, hk⟩
      obtain ⟨hl, hr, hk⟩ := hb d hed
      exact ⟨hxz.le.trans hl, hr, hk⟩
    · rw [pairwise_cons, pairwise_append]
      refine ⟨?_, ih.1.2, ig.1.2, ?_⟩
      · intro d hd
        rcases mem_append.mp hd with h | h
        · exact Or.inr ⟨(ha _ h).1, (ha _ h).2.1, by rintro rfl; contradiction⟩
        exact Or.inl (hb _ h).1
      intro d hd e he
      exact Or.inl ((ha d hd).2.1.trans (hb e he).1)
    intro he
    rcases mem_cons.mp he with he | he
    · have := (Prod.mk.inj he).2
      omega
    rcases mem_append.mp he with he | he
    · have : y ≤ z := (ha _ he).2.1
      omega
    have : z ≤ x := (hb _ he).1
    omega

private lemma plot_fill {m x y s : ℕ} {w : List ℕ} {D : List Chord}
    (h : Plot m x y s w D) (t : ℕ) (r : List ℕ) (hr : fill m t r) :
    fill m (s+t) (w ++ r) := by
  induction h generalizing t r with
  | done => simpa
  | @side x y s v B h ih =>
    simp only [cons_append, fill, slots, ↓reduceIte]
    exact ⟨by omega, by rw [show s + 1 + t - 1 + 0 = s + t by omega]; exact ih t r hr⟩
  | @cut x z y s j u v A B hj hu hv ih ig =>
    simp only [cons_append, append_assoc, fill, slots, if_neg hj.ne']
    refine ⟨by omega, ?_⟩
    rw [show s+1+t-1+(m*j+1) = (m*j+1)+(s+t) by omega]
    exact ih _ _ (ig t r hr)

private lemma build (m x k t : ℕ) (w : List ℕ) (h : fill m (k+t) w) :
    ∃ u v y D, w = u ++ v ∧ Plot m x y k u D ∧ fill m t v := by
  cases k with
  | zero => exact ⟨[], w, x, [], rfl, Plot.done x, by simpa using h⟩
  | succ k =>
    cases w with
    | nil => simp [fill] at h
    | cons j w =>
      rw [fill, show k+1+t-1 = k+t by omega] at h
      by_cases hj : j = 0
      · subst j
        have hh : fill m (k+t) w := by simpa [slots] using h.2
        obtain ⟨u, v, y, D, rfl, hu, hv⟩ := build m (x+1) k t w hh
        exact ⟨0 :: u, v, y, D, rfl, .side hu, hv⟩
      · have hh : fill m (m*j+1+(k+t)) w := by
          rw [add_comm]; simpa [slots, hj] using h.2
        obtain ⟨u, v, z, A, he, hu, hv⟩ := build m x (m*j+1) (k+t) w hh
        have hl : v.length < (j :: w).length := by rw [he, length_cons, length_append]; omega
        obtain ⟨a, b, y, B, he', ha, hb⟩ := build m z k t v hv
        exact ⟨j :: (u ++ a), b, y, (x,z) :: (A ++ B), by rw [he, he']; simp,
          .cut (Nat.pos_of_ne_zero hj) hu ha, hb⟩
termination_by w.length
decreasing_by all_goals simp_all only [length_cons]; all_goals omega

-- 在两次遍历中各保留尚未读到的后缀，从而可以分别比较内外两段。
private lemma forward {m x y s : ℕ} {w : List ℕ} {D : List Chord}
    (h : Plot m x y s w D) {z v E} (g : Plot m x z s v E)
    (r t : List ℕ) (eq : w ++ r = v ++ t) :
    y = z ∧ D = E ∧ r = t := by
  induction h generalizing z v E r t with
  | done =>
    cases g
    exact ⟨rfl, rfl, eq⟩
  | side h ih =>
    cases g with
    | side g => exact ih g _ _ (cons.inj eq).2
    | cut hj _ _ => have := (cons.inj eq).1; omega
  | @cut x a y s j u w A B hj hu hw ih ig =>
    cases g with
    | side g => have := (cons.inj eq).1; omega
    | @cut _ b _ _ k c d U V hk hc hd =>
      obtain ⟨rfl, he⟩ := cons.inj eq
      change (u ++ w) ++ r = (c ++ d) ++ t at he
      rw [append_assoc, append_assoc] at he
      obtain ⟨rfl, rfl, ht⟩ := ih hc _ _ he
      obtain ⟨rfl, rfl, rfl⟩ := ig hd _ _ ht
      exact ⟨rfl, rfl, rfl⟩

private def rightOf (x : ℕ) (R : List Chord) := ∀ d ∈ R, x ≤ d.1

private lemma further {m x y s : ℕ} {w : List ℕ} {D R : List Chord}
    (hm : 0 < m) (h : Plot m x y s w D) (hr : rightOf y R) : rightOf x (D ++ R) := by
  intro d hd
  rcases mem_append.mp hd with h' | h'
  · exact ((bounds hm h).1.1 d h').1
  have := (stats h).1
  exact le_trans (by omega : x ≤ y) (hr d h')

private lemma backward {m x y s : ℕ} {w : List ℕ} {D : List Chord}
    (hm : 0 < m) (h : Plot m x y s w D) {k v E} (g : Plot m x y k v E)
    {R T : List Chord} (hr : rightOf y R) (ht : rightOf y T) (eq : D ++ R = E ++ T) :
    s = k ∧ w = v ∧ R = T := by
  induction h generalizing k v E R T with
  | done =>
    have hk := (stats g).1
    have : k = 0 := by omega
    subst k
    cases g
    exact ⟨rfl, rfl, eq⟩
  | @side x y s w D h ih =>
    cases g with
    | done => have := (stats h).1; omega
    | side g =>
      obtain ⟨rfl, rfl, rfl⟩ := ih g hr ht eq
      exact ⟨rfl, rfl, rfl⟩
    | @cut _ z _ _ _ _ _ _ _ _ _ _ =>
      have h' := further hm h hr
      rw [eq] at h'
      have : x+1 ≤ x := h' (x,z) (by simp)
      omega
  | @cut x z y s j u w A B hj hu hw ih ig =>
    cases g with
    | done =>
      have := (stats hu).1
      have := (stats hw).1
      omega
    | side g =>
      have h' := further hm g ht
      rw [← eq] at h'
      have : x+1 ≤ x := h' (x,z) (by simp)
      omega
    | @cut _ b _ _ a c d U V ha hc hd =>
      have h1 := (Prod.mk.inj (cons.inj eq).1).2
      subst b
      have h2 := (cons.inj eq).2
      change (A ++ B) ++ R = (U ++ V) ++ T at h2
      rw [append_assoc, append_assoc] at h2
      obtain ⟨he, rfl, h3⟩ := ih hc (further hm hw hr) (further hm hd ht) h2
      have := Nat.eq_of_mul_eq_mul_left hm (Nat.succ.inj he)
      subst a
      obtain ⟨rfl, rfl, rfl⟩ := ig hd hr ht h3
      exact ⟨rfl, rfl, rfl⟩

-- 首弦把有序弦表分成内侧与右侧，二者仍然无交。
private lemma split_diagram {m x y z : ℕ} {D : List Chord}
    (h : diagram m x y ((x,z) :: D)) :
    ∃ A B, D = A ++ B ∧ diagram m x z A ∧ diagram m z y B ∧ (x,z) ∉ A := by
  have hp := pairwise_cons.mp h.2
  have aux (L : List Chord) (hl : L ⊆ D) (hlp : L.Pairwise before) :
      ∃ A B, L = A ++ B ∧ diagram m x z A ∧ diagram m z y B ∧ (x,z) ∉ A := by
    induction L with
    | nil => exact ⟨[], [], rfl, by simp [diagram]⟩
    | cons d L ih =>
      have hd := hl (show d ∈ d :: L by simp)
      have hh := h.1 d (mem_cons_of_mem _ hd)
      rcases hp.1 d hd with hr | hi
      · refine ⟨[], d :: L, rfl, by simp [diagram], ⟨?_, hlp⟩, by simp⟩
        intro e he
        refine ⟨?_, (h.1 e (mem_cons_of_mem _ (hl he))).2⟩
        rcases mem_cons.mp he with rfl | he
        · exact hr
        rcases (pairwise_cons.mp hlp).1 e he with h' | h'
        · obtain ⟨k, _, hdk⟩ := hh.2.2
          exact hr.trans (le_trans (by omega : d.1 ≤ d.2) h')
        exact hr.trans h'.1
      obtain ⟨A, B, he, ha, hb, hn⟩ := ih (fun _ h' => hl (mem_cons_of_mem _ h'))
        (pairwise_cons.mp hlp).2
      subst L
      refine ⟨d :: A, B, rfl, ⟨?_, ?_⟩, hb, ?_⟩
      · intro e he
        rcases mem_cons.mp he with rfl | he
        · exact ⟨hi.1, hi.2.1, hh.2.2⟩
        exact ha.1 _ he
      · exact pairwise_cons.mpr ⟨fun e h' => (pairwise_cons.mp hlp).1 e
          (mem_append_left _ h'), ha.2⟩
      exact fun h' => (mem_cons.mp h').elim (Ne.symm hi.2.2) hn
  exact aux D (by simp) hp.2

private lemma one_slot {m x y : ℕ} {w : List ℕ} {D : List Chord}
    (h : Plot m x y 1 w D) (hn : (x,y) ∉ D) : y = x+1 := by
  cases h with
  | side h => exact (stats h).2.2.2 rfl
  | cut _ _ hv =>
    have := (stats hv).2.2.2 rfl
    subst y
    simp at hn

private lemma parse (m x y : ℕ) (D : List Chord) (hm : 0 < m)
    (hxy : x ≤ y) (h : diagram m x y D) : ∃ s w, Plot m x y s w D := by
  by_cases he : x = y
  · subst y
    have hd : D = [] := by
      by_contra hne
      obtain ⟨d, hd⟩ := exists_mem_of_ne_nil D hne
      obtain ⟨hl, hr, _, _, hk⟩ := h.1 d hd
      omega
    subst D
    exact ⟨_, _, .done x⟩
  by_cases ha : ∃ z T, D = (x,z) :: T
  · obtain ⟨z, T, rfl⟩ := ha
    obtain ⟨_, hzy, k, hk, hz⟩ := h.1 (x,z) (by simp)
    change z ≤ y at hzy
    change z = x+m*k+1 at hz
    have hxz : x ≤ z := by omega
    obtain ⟨A, B, rfl, hA, hB, hno⟩ := split_diagram h
    obtain ⟨a, u, hu⟩ := parse m x z A hm hxz hA
    obtain ⟨b, v, hv⟩ := parse m z y B hm hzy hB
    have hu' := stats hu
    have hm' := Nat.mul_pos hm hk
    have ha : 1 < a := by
      by_contra! he'
      have heq : a = 1 := by omega
      subst a
      have := one_slot hu hno
      omega
    have heq : a = m*(k-u.sum)+1 := by rw [Nat.mul_sub]; omega
    have hku : 0 < k-u.sum := by
      by_contra! e
      rw [show k-u.sum = 0 by omega, mul_zero] at heq
      omega
    rw [heq] at hu
    exact ⟨_, _, .cut hku hu hv⟩
  have hd : diagram m (x+1) y D := by
    refine ⟨?_, h.2⟩
    intro d hd
    refine ⟨?_, (h.1 d hd).2⟩
    cases D with
    | nil => simp at hd
    | cons e L =>
      have hel := (h.1 e (by simp)).1
      have hex : x < e.1 := by
        refine lt_of_le_of_ne hel fun heq => ha ⟨e.2, L, ?_⟩
        rw [heq]
      rcases mem_cons.mp hd with rfl | hd
      · exact hex
      rcases (pairwise_cons.mp h.2).1 d hd with h' | h'
      · obtain ⟨_, _, _, _, hk⟩ := h.1 e (by simp)
        omega
      exact lt_of_lt_of_le hex h'.1
  obtain ⟨s, w, hw⟩ := parse m (x+1) y D hm (by omega) hd
  exact ⟨_, _, .side hw⟩
termination_by D.length + (y-x)
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [length_cons, length_append]
  all_goals omega

private lemma draw (m n : ℕ) (hm : 0 < m) (p : List ℕ) (_hs : p.sum = n) (hp : 0 ∉ p)
    (w : List ℕ) (hw : w ∈ faces m n p) :
    ∃! D, depicts m n w D ∧ diagram m 1 (m*n+1) D ∧ D.length + 1 = p.length := by
  obtain ⟨h, hf⟩ := Finset.mem_filter.mp hw
  have hperm := mem_orders.mp h
  cases w with
  | nil => exact False.elim hf
  | cons j v =>
    obtain ⟨hj, hv⟩ := hf
    obtain ⟨u, r, y, D, he, hu, hr⟩ := build m 1 (m*j) 0 (v ++ [0]) hv
    have hr' : r = [] := by cases r <;> simp_all only [fill, lt_self_iff_false, false_and]
    subst r
    rw [append_nil] at he
    subst u
    have hy := (stats hu).1
    have hs := hperm.sum_eq
    simp only [sum_cons, sum_append, sum_replicate, smul_eq_mul, mul_zero, zero_add,
      _hs] at hs
    have hmul : m*j + m*v.sum = m*n := by rw [← mul_add, hs]
    simp only [sum_append, sum_singleton, add_zero] at hy
    have hye : y = m*n+1 := by omega
    rw [hye] at hu
    refine ⟨D, ⟨⟨j, v, rfl, hj, hu⟩, (bounds hm hu).1, ?_⟩, ?_⟩
    · have hc := hperm.count_eq 0
      rw [count_cons, if_neg (by simp [hj.ne']), count_append, count_replicate_self,
        count_eq_zero_of_not_mem hp] at hc
      have hl := hperm.length_eq
      rw [length_cons, length_append, length_replicate] at hl
      have hlen := (stats hu).2.2.1
      simp only [length_append, length_singleton, count_append, count_cons_self, count_nil] at hlen
      omega
    rintro E ⟨⟨k, a, he, _, hg⟩, _⟩
    obtain ⟨rfl, rfl⟩ := cons.inj he
    exact (forward hg hu [] [] rfl).2.1

private lemma remove_zeros (v : List ℕ) :
    ∃ p : List ℕ, 0 ∉ p ∧ p.sum = v.sum ∧ v.Perm (replicate (v.count 0) 0 ++ p) := by
  let p := v.filter (fun i => !(i == 0))
  have hz : v.filter (fun i => i == 0) = replicate (v.count 0) 0 := by
    apply eq_replicate_iff.mpr
    exact ⟨count_eq_length_filter.symm, fun _ hi => eq_of_beq (mem_filter.mp hi).2⟩
  have he := (filter_append_perm (fun i => i == 0) v).symm
  rw [hz] at he
  refine ⟨p, by simp [p], ?_, he⟩
  simpa [p, sum_replicate] using he.sum_eq.symm

private lemma recover (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (D : List Chord) (h : diagram m 1 (m*n+1) D) :
    ∃! w, depicts m n w D ∧ ∃ p : List ℕ, p.sum = n ∧ 0 ∉ p ∧ w ∈ faces m n p := by
  obtain ⟨s, w, hw⟩ := parse m 1 (m*n+1) D hm (by omega) h
  have hs := stats hw
  have hmn := Nat.mul_pos hm hn
  have hpos : 0 < s := by omega
  have hfill : fill m s w := by simpa using plot_fill hw 0 [] rfl
  obtain hnil | ⟨v, a, he⟩ := eq_nil_or_concat w
  · subst w; simp [fill] at hfill; omega
  rw [concat_eq_append] at he
  subst w
  have ha : a = 0 := by
    by_contra hh
    have aux (u : List ℕ) (k : ℕ) : ¬ fill m k (u ++ [a]) := by
      induction u generalizing k with
      | nil => simp [fill, slots, hh]
      | cons j u ih =>
        rw [cons_append, fill]
        exact fun h' => ih _ h'.2
    exact aux _ _ hfill
  subst a
  have he := hs.1
  simp only [sum_append, sum_singleton, add_zero] at he
  have hlt : v.sum < n := by
    by_contra! e
    have := Nat.mul_le_mul_left m e
    omega
  let j := n-v.sum
  have hj : 0 < j := by unfold j; omega
  have hj' : s = m*j := by unfold j; rw [Nat.mul_sub]; omega
  subst s
  refine ⟨j :: v, ⟨⟨j, v, rfl, hj, hw⟩, ?_⟩, ?_⟩
  · obtain ⟨p, hp, hp', hv⟩ := remove_zeros (j :: v)
    rw [sum_cons] at hp'
    have hc := hs.2.1
    rw [count_append, count_cons_self, count_nil] at hc
    have hc' : (j :: v).count 0 = m*n-1 := by
      rw [count_cons, if_neg (by simp [hj.ne'])]
      omega
    rw [hc'] at hv
    exact ⟨p, by unfold j at hp'; omega, hp, Finset.mem_filter.mpr
      ⟨mem_orders.mpr hv, hj, hfill⟩⟩
  rintro u ⟨⟨k, t, rfl, _, hg⟩, _⟩
  have hright : rightOf (m*n+1) [] := by simp [rightOf]
  obtain ⟨hk, ht, _⟩ := backward hm hg hw hright hright rfl
  rw [Nat.eq_of_mul_eq_mul_left hm hk, append_cancel_right ht]

-- 把同层连续的 m+1 个边位括成一组，插入一条新弦。
private lemma wrap {m x y : ℕ} {w : List ℕ} {D : List Chord} (q : ℕ)
    (h : Plot m x y (q+1+m) w D) :
    ∃ v E, Plot m x y (q+1) v E ∧ D ⊆ E ∧ E.length = D.length+1 := by
  induction q generalizing x w D with
  | zero =>
    rw [show 0+1+m = m*1+1 by omega] at h
    refine ⟨_, _, .cut (by decide : 0 < 1) h (.done y), ?_, by simp⟩
    intro d hd
    exact mem_cons_of_mem _ (mem_append_left _ hd)
  | succ q ih =>
    rw [show q+1+1+m = q+1+m+1 by omega] at h
    cases h with
    | side h =>
      obtain ⟨_, _, hv, hsub, hl⟩ := ih h
      exact ⟨_, _, .side hv, hsub, hl⟩
    | cut hj hu hw =>
      obtain ⟨_, _, hv, hsub, hl⟩ := ih hw
      refine ⟨_, _, .cut hj hu hv, ?_, by simp [hl, add_assoc]⟩
      intro d hd
      simp only [mem_cons, mem_append] at hd ⊢
      exact hd.imp_right fun h' => h'.imp_right (fun e => hsub e)

private lemma reduce_slots {m x y : ℕ} {w : List ℕ} {D : List Chord} (q k : ℕ)
    (hq : 0 < q) (h : Plot m x y (q+m*k) w D) :
    ∃ v E, Plot m x y q v E ∧ D ⊆ E ∧ E.length = D.length+k := by
  induction k generalizing w D with
  | zero =>
    simp only [mul_zero, add_zero] at h
    exact ⟨w, D, h, by simp, rfl⟩
  | succ k ih =>
    have he : q+m*(k+1) = (q+m*k-1)+1+m := by rw [mul_add]; omega
    rw [he] at h
    obtain ⟨v, E, hv, hs, hl⟩ := wrap _ h
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q+m*k)] at hv
    obtain ⟨a, B, ha, hb, hc⟩ := ih hv
    exact ⟨a, B, ha, fun _ h' => hb (hs h'), by omega⟩

private lemma refine_inside {m x y s : ℕ} {w : List ℕ} {D : List Chord}
    (h : Plot m x y s w D) :
    ∃ v E, Plot m x y s v E ∧ D ⊆ E ∧ E.length = w.sum := by
  induction h with
  | done => exact ⟨[], [], .done _, by simp, rfl⟩
  | side _ ih =>
    obtain ⟨_, _, hv, hs, hl⟩ := ih
    exact ⟨_, _, .side hv, hs, by simpa using hl⟩
  | @cut x z y s j u w A B hj hu hw ih ig =>
    obtain ⟨c, C, hc, hs, hl⟩ := ih
    obtain ⟨d, F, hd, ht, hf⟩ := ig
    have he : m*j+1 = (m+1)+m*(j-1) := by
      have hj' : m ≤ m*j := by simpa using Nat.mul_le_mul_left m hj
      rw [Nat.mul_sub, mul_one]; omega
    rw [he] at hc
    obtain ⟨e, G, hg, hn, hgl⟩ := reduce_slots (m+1) (j-1) (by omega) hc
    rw [show m+1 = m*1+1 by omega] at hg
    refine ⟨_, _, .cut (by decide : 0 < 1) hg hd, ?_, ?_⟩
    · intro a ha
      simp only [mem_cons, mem_append] at ha ⊢
      exact ha.imp_right fun h' => h'.imp (fun t => hn (hs t)) (fun t => ht t)
    simp only [length_cons, length_append, sum_cons, sum_append]
    omega

private lemma extend_diagram {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (D : List Chord) (h : diagram m 1 (m*n+1) D) :
    ∃ E, diagram m 1 (m*n+1) E ∧ D ⊆ E ∧ E.length + 1 = n := by
  obtain ⟨_, ⟨⟨j, v, _, hj, hw⟩, _⟩, _⟩ := recover m n hm hn D h
  obtain ⟨w, F, hf, hs, hl⟩ := refine_inside hw
  have he : m*j = m+m*(j-1) := by
    have : m ≤ m*j := by simpa using Nat.mul_le_mul_left m hj
    rw [Nat.mul_sub, mul_one]; omega
  rw [he] at hf
  obtain ⟨a, E, ha, ht, he'⟩ := reduce_slots m (j-1) hm hf
  refine ⟨E, (bounds hm ha).1, fun _ h' => ht (hs h'), ?_⟩
  have hy := (stats hw).1
  have : n = j + (v ++ [0]).sum := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [mul_add]
    omega
  omega

private lemma distinct {m x y : ℕ} {D : List Chord} (h : diagram m x y D) :
    D.Nodup := by
  refine List.Pairwise.imp_of_mem ?_ h.2
  intro a b ha _ hab he
  subst b
  obtain ⟨_, _, _, _, hk⟩ := h.1 a ha
  exact hab.elim (fun h' => by omega) (fun h' => h'.2.2 rfl)

private lemma size_type {m n : ℕ} (hm : 0 < m) {p w : List ℕ} {D : List Chord}
    (hs : p.sum = n) (hp : 0 ∉ p) (hw : w ∈ faces m n p) (hd : depicts m n w D) :
    diagram m 1 (m*n+1) D ∧ D.length + 1 = p.length := by
  obtain ⟨E, ⟨he, h⟩, _⟩ := draw m n hm p hs hp w hw
  obtain ⟨j, v, rfl, _, hu⟩ := hd
  obtain ⟨k, t, heq, _, hv⟩ := he
  obtain ⟨rfl, rfl⟩ := cons.inj heq
  rw [(forward hu hv [] [] rfl).2.1]
  exact h

private lemma ones (p : List ℕ) (hp : 0 ∉ p) :
    p.length ≤ p.sum ∧ (p.length = p.sum → p = replicate p.length 1) := by
  induction p with
  | nil => simp
  | cons j p ih =>
    simp only [mem_cons, not_or] at hp
    obtain ⟨hl, he⟩ := ih hp.2
    rw [length_cons, sum_cons, replicate_succ]
    refine ⟨by omega, fun h => ?_⟩
    exact congrArg₂ List.cons (by omega) (he (by omega))

private lemma facet_iff (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (D : List Chord) :
    facet m n D ↔ ∃ w ∈ faces m n (replicate n 1), depicts m n w D := by
  constructor
  · rintro ⟨hd, hmax⟩
    obtain ⟨w, ⟨hw, p, hs, hp, hf⟩, _⟩ := recover m n hm hn D hd
    obtain ⟨E, he, hsub, hl⟩ := extend_diagram hm hn D hd
    have le := (distinct he).length_le_of_subset (hmax E he hsub)
    have hsiz := (size_type hm hs hp hf hw).2
    have ⟨h1, h2⟩ := ones p hp
    have eq := h2 (by omega)
    rw [show p.length = n by omega] at eq
    exact ⟨w, eq ▸ hf, hw⟩
  rintro ⟨w, hf, hw⟩
  obtain ⟨hd, hl⟩ := size_type hm (diag_sum n) (diag_nonzero n) hf hw
  rw [length_replicate] at hl
  refine ⟨hd, fun E he hsub => ?_⟩
  obtain ⟨F, _, hef, hlen⟩ := extend_diagram hm hn E he
  have hle := (distinct he).length_le_of_subset hef
  have hde : D.toFinset ⊆ E.toFinset := fun _ ha => mem_toFinset.mpr (hsub (mem_toFinset.mp ha))
  have heq := Finset.eq_of_subset_of_card_le hde (by
    rw [toFinset_card_of_nodup (distinct he), toFinset_card_of_nodup (distinct hd)]
    omega)
  intro d ha
  exact mem_toFinset.mp (heq.symm ▸ mem_toFinset.mpr ha : d ∈ D.toFinset)

end Cataland

open Cataland

theorem OMA.solution : type_of% @OMA.S_mo_444246_c2.main := by
  intro m n hm hn
  exact ⟨coefficient m n hm hn, diagonal m n hm hn,
    fun hl => ⟨cover m n hm hn hl, unique_family m n, family_count m n hm hn⟩,
    draw m n hm, recover m n hm hn, facet_iff m n hm hn⟩
