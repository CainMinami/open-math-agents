import OMAStatements.S_mo_242388_c2

section

open OMA.S_mo_242388_c2 Filter Finset
open scoped BigOperators Topology

namespace StonePairs

variable {n : ℕ}

instance : Nonempty (Assignment n) := ⟨id⟩

/-- 两个位置的异桶指示量。 -/
noncomputable def apart (x y : Fin n) : ℝ := 1 - if x = y then 1 else 0

lemma row (y : Fin n) : ∑ x : Fin n, apart x y = (n : ℝ) - 1 := by
  simp [apart, sum_sub_distrib]

/-- 用一个独立均匀位置重抽 f x。交换新旧坐标保持均匀分布。 -/
lemma redraw (x : Fin n) (F : Assignment n → ℝ) :
    (𝔼 f, F f) = 𝔼 f, 𝔼 y, F (Function.update f x y) := by
  have : Nonempty (Fin n) := ⟨x⟩
  have inv : Function.Involutive fun p : Assignment n × Fin n =>
      (Function.update p.1 x p.2, p.1 x) := fun p => by simp
  have he := Fintype.expect_bijective _ inv.bijective
    (fun p => F (Function.update p.1 x p.2)) (fun p => F p.1) fun _ => rfl
  rw [← univ_product_univ, expect_product, expect_product] at he
  simpa only [Fintype.expect_const] using he.symm

/-- 单独抽出映射在 x 处的坐标。其余坐标固定时，x 的去向仍是均匀的。 -/
lemma oneStep (x y : Fin n) :
    (𝔼 f : Assignment n, apart (f x) (f y)) = (1 - 1 / (n : ℝ)) * apart x y := by
  by_cases h : y = x
  · simp [h, apart]
  have : Nonempty (Fin n) := ⟨x⟩
  have aux (z : Fin n) : (𝔼 u, apart u z) = 1 - 1 / (n : ℝ) := by
    simp [Fintype.expect_eq_sum_div_card, row, sub_div, x.pos.ne']
  rw [redraw x]
  simp only [Function.update_self, Function.update_of_ne h, aux, Fintype.expect_const]
  simp [apart, Ne.symm h]

lemma hist (i : ℕ) (F : Assignment n → ℝ) :
    (𝔼 s : Fin (i + 1) → Assignment n, F (destination (i + 1) s)) =
      𝔼 s : Fin i → Assignment n, 𝔼 f : Assignment n, F (f ∘ destination i s) := by
  rw [← Fintype.expect_equiv (Fin.consEquiv fun _ => Assignment n)
    (fun p => F (p.1 ∘ destination i p.2)) (fun s => F (destination (i + 1) s)) fun _ => rfl,
    ← univ_product_univ, expect_product, expect_comm]

lemma atTime (i : ℕ) (x y : Fin n) :
    (𝔼 s : Fin i → Assignment n, apart (destination i s x) (destination i s y)) =
      (1 - 1 / (n : ℝ)) ^ i * apart x y := by
  induction i with
  | zero => simp [destination]
  | succ i ih =>
    rw [hist i fun g => apart (g x) (g y)]
    simp only [Function.comp_apply, oneStep, ← mul_expect, ih, pow_succ', mul_assoc]

/-- 有序异桶石子对数，按第一颗所在的桶求和。 -/
noncomputable def separated (g : Assignment n) : ℝ :=
  ∑ j, (load g j : ℝ) * ((n : ℝ) - load g j)

lemma byBucket (g : Assignment n) :
    separated g = ∑ y, ∑ x, apart (g x) (g y) := by
  have aux (y : Fin n) : ∑ x, apart (g x) (g y) = (n : ℝ) - load g (g y) := by
    simp [apart, load]
  simp only [aux, ← sum_fiberwise' univ g fun j => (n : ℝ) - load g j]
  simp [separated, load, mul_sub, sum_sub_distrib]

lemma meanSeparated (n i : ℕ) :
    (𝔼 s : Fin i → Assignment n, separated (destination i s)) =
      (n : ℝ) * (n - 1 : ℝ) * (1 - 1 / (n : ℝ)) ^ i := by
  simp [byBucket, expect_sum_comm, atTime, ← mul_sum, row]
  ring

lemma mass (g : Assignment n) : ∑ j, (load g j : ℝ) = (n : ℝ) := by
  simpa [load] using sum_fiberwise univ g (fun _ => (1 : ℝ))

lemma sep_nonneg (g : Assignment n) : 0 ≤ separated g :=
  byBucket g ▸ sum_nonneg fun _ _ => sum_nonneg fun _ _ => sub_nonneg.2 (by split <;> norm_num)

lemma mem_heavy {g : Assignment n} {k : ℕ} {j : Fin n} (hk : 0 < k) :
    j ∈ heavy g k ↔ k ≤ load g j := by
  simp [heavy]; omega

lemma reserve {g : Assignment n} {b k : ℕ} (hk : 0 < k) (h : b ≤ (heavy g k).card) :
    b * k ≤ ∑ j, min (load g j) k :=
  (Nat.mul_le_mul_right k h).trans <|
    (card_nsmul_le_sum _ (fun j => min (load g j) k) k fun j hj =>
      le_min ((mem_heavy hk).1 hj) le_rfl).trans <| sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- 对每个达标桶，至少有 k(k-1) 个有序的不同石子对落在同一桶。 -/
lemma togetherBound (g : Assignment n) (b k : ℕ) (hk : 0 < k) :
    (b : ℝ) * k * (k - 1 : ℝ) * hit g b k ≤
      (n : ℝ) * (n - 1 : ℝ) - separated g := by
  let f (j : Fin n) := (load g j : ℝ) * (load g j - 1 : ℝ)
  have hf (j : Fin n) : 0 ≤ f j := by
    cases h : load g j <;> simp [f, h] <;> positivity
  have eq : (n : ℝ) * (n - 1 : ℝ) - separated g = ∑ j, f j := by
    simp only [f, separated, mul_sub, sum_sub_distrib, ← sum_mul, mass]
    ring
  rw [eq, hit]
  split_ifs with h
  · have hk1 : (0 : ℝ) ≤ k - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hk)
    have := card_nsmul_le_sum (heavy g k) f (k * (k - 1 : ℝ)) fun j hj => by
      have hu : (k : ℝ) ≤ load g j := by exact_mod_cast (mem_heavy hk).1 hj
      exact mul_le_mul hu (sub_le_sub_right hu _) hk1 (Nat.cast_nonneg _)
    rw [nsmul_eq_mul] at this
    refine le_trans ?_ (this.trans (sum_le_univ_sum_of_nonneg hf))
    rw [mul_one, mul_assoc]
    gcongr
  · simpa using sum_nonneg fun j _ => hf j

/-- 最大桶也未达标时，每颗石子都与至少 n-k+1 颗石子分开。 -/
lemma missBound (g : Assignment n) (k : ℕ) (hk : 0 < k) :
    (n : ℝ) * ((n : ℝ) - k + 1) * (1 - hit g 1 k) ≤ separated g := by
  rw [hit]
  split_ifs with h
  · simpa using sep_nonneg g
  · rw [sub_zero, mul_one]
    nth_rw 1 [← mass g]
    rw [sum_mul]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : load g j < k := not_le.1 fun he => h (card_pos.2 ⟨j, (mem_heavy hk).2 he⟩)
    have : (load g j : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith

/-- 每个达标桶预留 k 颗，余下的石子总共至多 n-bk 颗。
异桶对数的下界在一个桶容纳所有余量、另 b-1 个桶各装 k 颗时取到。 -/
lemma splitBound (g : Assignment n) (b k : ℕ) (hk : 0 < k) :
    ((b : ℝ) - 1) * k * (2 * n - (b : ℝ) * k) * hit g b k ≤ separated g := by
  rw [hit]
  split_ifs with h
  · rw [mul_one]
    let r (j : Fin n) : ℝ := min (load g j : ℝ) k
    have hr (j : Fin n) : r j ≤ load g j := min_le_left _ _
    have rk (j : Fin n) : r j ≤ k := min_le_right _ _
    have total : (b : ℝ) * k ≤ ∑ j, r j := by simp only [r]; exact_mod_cast reserve hk h
    have cap : (b : ℝ) * k ≤ n := total.trans ((sum_le_sum fun j _ => hr j).trans_eq (mass g))
    have hjmax (j : Fin n) : (load g j : ℝ) ≤ (n : ℝ) - (b : ℝ) * k + k := by
      have hs := single_le_sum (f := fun a => (load g a : ℝ) - r a)
        (fun a _ => sub_nonneg.2 (hr a)) (mem_univ j)
      rw [sum_sub_distrib, mass] at hs
      linarith only [hs, total, rk j]
    have S : ∑ j, (((b : ℝ) * k - 2 * k) * load g j + ((n : ℝ) - (b : ℝ) * k + k) * r j) ≤
        separated g := sum_le_sum fun j _ => by
      linarith only [mul_nonneg (sub_nonneg.2 (hr j)) (sub_nonneg.2 (hjmax j)),
        mul_nonneg (sub_nonneg.2 (rk j)) (Nat.cast_nonneg (α := ℝ) (load g j))]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass] at S
    linarith only [S, mul_le_mul_of_nonneg_left total
      (add_nonneg (sub_nonneg.2 cap) (Nat.cast_nonneg (α := ℝ) k))]
  · simpa using sep_nonneg g

lemma impossible (i b k : ℕ) (hk : 0 < k) (h : n < b * k) :
    tailProb n i b k = 0 :=
  expect_eq_zero fun s _ => if_neg fun he => h.not_ge <| (reserve hk he).trans <|
    (sum_le_sum fun _ _ => min_le_left _ _).trans_eq (by exact_mod_cast mass (destination i s))

lemma togetherTail (n i b k : ℕ) (hk : 0 < k) :
    (b : ℝ) * k * (k - 1 : ℝ) * tailProb n i b k ≤
      (n : ℝ) * (n - 1 : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ i) := by
  have he := expect_le_expect (s := univ) fun s _ => togetherBound (destination (n := n) i s) b k hk
  rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, meanSeparated] at he
  rwa [mul_one_sub]

lemma splitTail (n i b k : ℕ) (hk : 0 < k) :
    ((b : ℝ) - 1) * k * (2 * n - (b : ℝ) * k) * tailProb n i b k ≤
      (n : ℝ) * (n - 1 : ℝ) * (1 - 1 / (n : ℝ)) ^ i := by
  rw [tailProb, mul_expect, ← meanSeparated]
  exact expect_le_expect fun s _ => splitBound (destination i s) b k hk

lemma missTail (i k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ((n : ℝ) - k + 1) * (1 - tailProb n i 1 k) ≤
      ((n : ℝ) - 1) * (1 - 1 / (n : ℝ)) ^ i := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.2 hn : (0 : ℝ) < n)
  have he := expect_le_expect (s := univ) fun s _ => missBound (destination (n := n) i s) k hk
  rw [← mul_expect, expect_sub_distrib, Fintype.expect_const] at he
  rw [← mul_assoc, ← mul_assoc (n : ℝ) ((n : ℝ) - 1), ← meanSeparated]
  exact he

lemma base_nonneg (hn : 0 < n) : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) :=
  sub_nonneg.2 (div_le_self zero_le_one (Nat.one_le_cast.2 hn))

/-- 已占用 t 中各桶时，再放一组的期望增量为 1 - |t|/n。 -/
lemma insertMean (t : Finset (Fin n)) (hn : 0 < n) :
    (𝔼 y : Fin n, ((insert y t).card : ℝ)) =
      1 + (1 - 1 / (n : ℝ)) * t.card := by
  have e (y : Fin n) : ((insert y t).card : ℝ) = t.card + 1 - if y ∈ t then 1 else 0 := by
    rw [card_insert_eq_ite]; split_ifs <;> simp
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [Fintype.expect_eq_sum_div_card, e, sum_sub_distrib]
  field_simp
  ring

/-- m 个非空桶做一次转移，平均至少减少 m(m-1)/(3n) 个。 -/
lemma imageLoss (s : Finset (Fin n)) (hn : 0 < n) :
    (𝔼 f : Assignment n, ((s.image f).card : ℝ)) ≤
      (s.card : ℝ) - (s.card : ℝ) * (s.card - 1 : ℝ) / (3 * n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have eq (f : Assignment n) (y : Fin n) :
        (insert x s).image (Function.update f x y) = insert y (s.image f) := by
      rw [image_insert, Function.update_self]
      congr 1
      exact image_congr fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hx) _ _
    rw [redraw x]
    simp only [eq, insertMean _ hn, expect_add_distrib, Fintype.expect_const, ← mul_expect,
      card_insert_of_notMem hx, Nat.cast_add_one]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (base_nonneg hn))).trans ?_
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hs : (s.card : ℝ) ≤ n := by exact_mod_cast card_finset_fin_le s
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sub_nonneg.2 hs)]

def occupied (g : Assignment n) : ℕ := (univ.image g).card

lemma occupied_pos (g : Assignment n) (hn : 0 < n) : 0 < occupied g :=
  card_pos.2 ⟨g ⟨0, hn⟩, mem_image_of_mem _ (mem_univ _)⟩

noncomputable def potential (m : ℕ) : ℝ := 1 - 1 / (m : ℝ)

lemma tangent {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    potential r ≤ potential m + ((r : ℝ) - m) / (m : ℝ) ^ 2 := by
  have : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have : (0 : ℝ) < r := Nat.cast_pos.2 hr
  unfold potential
  field_simp
  nlinarith [sq_nonneg ((r : ℝ) - m)]

lemma drift (g : Assignment n) (hn : 0 < n) :
    (𝔼 f : Assignment n, potential (occupied (f ∘ g))) ≤
      (1 - 1 / (3 * (n : ℝ))) * potential (occupied g) := by
  have hm := occupied_pos g hn
  have : (0 : ℝ) < occupied g := Nat.cast_pos.2 hm
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := expect_le_expect (s := univ) fun f _ => tangent hm (occupied_pos (f ∘ g) hn)
  rw [expect_add_distrib, Fintype.expect_const, ← expect_div, expect_sub_distrib,
    Fintype.expect_const] at h
  have hsize : (𝔼 f : Assignment n, (occupied (f ∘ g) : ℝ)) ≤
      (occupied g : ℝ) - (occupied g : ℝ) * (occupied g - 1 : ℝ) / (3 * n) := by
    simpa only [occupied, image_image] using imageLoss (univ.image g) hn
  refine h.trans ((add_le_add le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right hsize _) (sq_nonneg _))).trans ?_)
  unfold potential
  field_simp
  linarith

lemma meanPotential (i : ℕ) (hn : 0 < n) :
    (𝔼 s : Fin i → Assignment n, potential (occupied (destination i s))) ≤
      (1 - 1 / (3 * (n : ℝ))) ^ i := by
  induction i with
  | zero =>
    simp only [destination, Fintype.expect_const, pow_zero, potential]
    exact sub_le_self _ (by positivity)
  | succ i ih =>
    rw [hist i fun g => potential (occupied g), pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left ih
      (by exact_mod_cast base_nonneg (n := 3 * n) (by omega)))
    rw [mul_expect]
    exact expect_le_expect fun s _ => drift (destination i s) hn

lemma twoStones (i : ℕ) (hn : 2 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ i ≤ tailProb n i 2 1 := by
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (α := Fin n) (by simpa)
  have aux (g : Assignment n) : apart (g x) (g y) ≤ hit g 2 1 := by
    by_cases he : g x = g y
    · rw [apart, if_pos he, sub_self, hit]; positivity
    · exact (sub_le_self _ (by positivity)).trans_eq (if_pos <| one_lt_card.2
        ⟨g x, (mem_heavy one_pos).2 (card_pos.2 ⟨x, by simp⟩), g y,
          (mem_heavy one_pos).2 (card_pos.2 ⟨y, by simp⟩), he⟩).symm
  have he := expect_le_expect (s := univ) fun s _ => aux (destination i s)
  rw [atTime, apart, if_neg hxy, sub_zero, mul_one] at he
  exact he

lemma collapsed (g : Assignment n) (hn : 0 < n) (hm : occupied g = 1) (b k : ℕ) :
    hit g b k = if b = 0 ∨ (b = 1 ∧ k ≤ n) then 1 else 0 := by
  obtain ⟨y, hy⟩ := card_eq_one.1 hm
  have hl (j : Fin n) : load g j = if y = j then n else 0 := by
    have hall (x : Fin n) : g x = y := by simpa [hy] using mem_image_of_mem g (mem_univ x)
    by_cases hj : y = j <;> simp [load, hall, hj]
  have ht : heavy g k = if k ≤ n then {y} else ∅ := by
    ext j
    by_cases hj : y = j <;> by_cases hk : k ≤ n <;> simp [heavy, hl, hk, hj, eq_comm] <;> omega
  refine if_congr ?_ rfl rfl
  rw [ht]
  split <;> simp <;> omega

lemma pointError (g : Assignment n) (hn : 0 < n) (b k : ℕ) :
    |hit g b k - (if b = 0 ∨ (b = 1 ∧ k ≤ n) then 1 else 0)| ≤
      2 * potential (occupied g) := by
  by_cases hm : occupied g = 1
  · rw [collapsed g hn hm, hm]
    norm_num [potential]
  have := occupied_pos g hn
  have : (2 : ℝ) ≤ occupied g := by exact_mod_cast (show 2 ≤ occupied g by omega)
  apply le_trans (b := 1)
  · unfold hit
    split_ifs <;> norm_num
  · unfold potential
    linarith [one_div_le_one_div_of_le two_pos this]

lemma uniformTail (i b k : ℕ) (hn : 0 < n) :
    |tailProb n i b k - (if b = 0 ∨ (b = 1 ∧ k ≤ n) then 1 else 0)| ≤
      2 * Real.exp (-((i : ℝ) / n / 3)) := by
  rw [tailProb, ← Fintype.expect_const (ι := Fin i → Assignment n)
    (if b = 0 ∨ (b = 1 ∧ k ≤ n) then (1 : ℝ) else 0), ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans
    ((expect_le_expect fun s _ => pointError (destination i s) hn b k).trans ?_)
  rw [← mul_expect]
  refine mul_le_mul_of_nonneg_left ((meanPotential i hn).trans ?_) zero_le_two
  refine (pow_le_pow_left₀ (by exact_mod_cast base_nonneg (n := 3 * n) (by omega))
    (Real.one_sub_le_exp_neg _) i).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

end StonePairs

open StonePairs

theorem OMA.solution : type_of% @OMA.S_mo_242388_c2.main := by
  refine ⟨fun n i b k hn _ hk => ⟨impossible i b k hk, togetherTail n i b k hk,
    splitTail n i b k hk, fun h => h ▸ missTail i k hn hk⟩, @twoStones, @uniformTail,
    fun i b k hi => ?_⟩
  refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun n hn =>
    uniformTail (i n) (b n) (k n) hn) ?_
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hi.atTop_div_const (three_pos (α := ℝ)))).const_mul 2

end
