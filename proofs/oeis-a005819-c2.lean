import OMAStatements.S_oeis_a005819_c2

open Finset
namespace OMA.S_oeis_a005819_c2

/- 在区间 [0,1] 中按大小排列分母不超过 n 的既约分数。
   相邻两项 a < b 之间没有分母不超过 n 的分数。 -/

def level (q : ℕ) : Finset ℚ :=
  ((range q).filter fun p => q.Coprime p).image fun p : ℕ => (p : ℚ) / q

def lefts (n : ℕ) : Finset ℚ := (Icc 1 n).biUnion level

def grid (n : ℕ) : Finset ℚ := insert 1 (lefts n)

variable {n i j d q : ℕ} {a b x y : ℚ}

lemma quotient_den (z : ℤ) (hd : 0 < d) : ((z : ℚ) / d).den ≤ d := by
  apply Nat.le_of_dvd hd
  apply Int.natCast_dvd_natCast.mp
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd z (d : ℤ)

lemma reduced_den {p : ℕ} (hq : 0 < q) (h : q.Coprime p) :
    ((p : ℚ) / q).den = q := by
  have H := Rat.den_div_eq_of_coprime (a := (p : ℤ)) (b := (q : ℤ))
    (by exact_mod_cast hq) (by simpa using h.symm)
  simpa using H

lemma mem_level : x ∈ level q ↔ 0 ≤ x ∧ x < 1 ∧ x.den = q := by
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hp, hc⟩ := mem_filter.mp hp
    have h := mem_range.mp hp
    have hq : 0 < q := by omega
    refine ⟨by positivity, ?_, reduced_den hq hc⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℚ) < q), one_mul]
    exact_mod_cast h
  · rintro ⟨hx, h1, rfl⟩
    have he : (x.num.natAbs : ℚ) = x.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)]
    refine mem_image.mpr ⟨x.num.natAbs, mem_filter.mpr ⟨mem_range.mpr ?_, x.reduced.symm⟩,
      by rw [he, Rat.num_div_den]⟩
    have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    have h' : (x.num.natAbs : ℚ) < x.den := by
      rw [he, ← Rat.den_mul_eq_num]
      exact mul_lt_of_lt_one_right hd h1
    exact_mod_cast h'

lemma mem_lefts : x ∈ lefts n ↔ 0 ≤ x ∧ x < 1 ∧ x.den ≤ n := by
  constructor
  · intro hx
    obtain ⟨q, hq, h⟩ := mem_biUnion.mp hx
    obtain ⟨h0, h1, rfl⟩ := mem_level.mp h
    exact ⟨h0, h1, (mem_Icc.mp hq).2⟩
  · rintro ⟨h0,h1,hd⟩
    exact mem_biUnion.mpr ⟨x.den, mem_Icc.mpr ⟨x.den_pos, hd⟩, mem_level.mpr ⟨h0,h1,rfl⟩⟩

lemma mem_grid (hn : 0 < n) : x ∈ grid n ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ n := by
  rw [grid, mem_insert, mem_lefts]
  constructor
  · rintro (rfl | ⟨h0,h1,hd⟩)
    · exact ⟨zero_le_one, le_rfl, by simpa using (show 1 ≤ n from hn)⟩
    · exact ⟨h0,h1.le,hd⟩
  · rintro ⟨h0,h1,hd⟩
    exact h1.eq_or_lt.imp_right fun h => ⟨h0,h,hd⟩

def choices (n : ℕ) : Finset (Σ _ : ℚ, ℕ) :=
  (lefts n).sigma (fun a => Icc a.den n)

lemma choices_card (n : ℕ) :
    (choices n).card = ∑ q ∈ Icc 1 n, (n - q + 1) * Nat.totient q := by
  have hd : (↑(Icc 1 n) : Set ℕ).PairwiseDisjoint level := by
    intro u _ v _ huv
    refine disjoint_left.mpr fun z hu hv => huv ?_
    exact (mem_level.mp hu).2.2.symm.trans (mem_level.mp hv).2.2
  rw [choices, card_sigma, lefts, sum_biUnion hd]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq0,hqn⟩ := mem_Icc.mp hq
  rw [sum_const_nat (m := n - q + 1) (by
    intro z hz
    rw [Nat.card_Icc, (mem_level.mp hz).2.2]
    omega), mul_comm]
  congr 1
  unfold level Nat.totient
  apply card_image_of_injOn
  intro p _ r _ h
  have hq' : (q : ℚ) ≠ 0 := by positivity
  exact Nat.cast_injective (R := ℚ) ((div_left_inj' hq').mp h)

structure Gap (n : ℕ) (a b : ℚ) : Prop where
  left : 0 ≤ a
  lt : a < b
  right : b ≤ 1
  da : a.den ≤ n
  db : b.den ≤ n
  between : ∀ c : ℚ, a < c → c < b → n < c.den

lemma next_gap (ha : a ∈ lefts n) : ∃ b, Gap n a b := by
  obtain ⟨h0,h1,hd⟩ := mem_lefts.mp ha
  have hn := a.den_pos.trans_le hd
  let s := (grid n).filter fun b => a < b
  have hs : s.Nonempty := ⟨1, mem_filter.mpr ⟨mem_insert_self .., h1⟩⟩
  obtain ⟨hb,hab⟩ := mem_filter.mp (s.min'_mem hs)
  obtain ⟨_,hb1,hbd⟩ := (mem_grid hn).mp hb
  refine ⟨_, h0, hab, hb1, hd, hbd, ?_⟩
  intro c hac hcb
  by_contra! hc
  exact hcb.not_ge (s.min'_le c (mem_filter.mpr
    ⟨(mem_grid hn).mpr ⟨h0.trans hac.le, hcb.le.trans hb1, hc⟩, hac⟩))

lemma prev_gap (hb : b ∈ grid n) (hb0 : 0 < b) (hn : 0 < n) : ∃ a, Gap n a b := by
  obtain ⟨_,hb1,hbd⟩ := (mem_grid hn).mp hb
  let s := (grid n).filter fun a => a < b
  have hs : s.Nonempty := ⟨0, mem_filter.mpr
    ⟨(mem_grid hn).mpr ⟨le_rfl, zero_le_one, by simpa using (show 1 ≤ n from hn)⟩, hb0⟩⟩
  obtain ⟨ha,hab⟩ := mem_filter.mp (s.max'_mem hs)
  obtain ⟨ha0,_,had⟩ := (mem_grid hn).mp ha
  refine ⟨_, ha0, hab, hb1, had, hbd, ?_⟩
  intro c hac hcb
  by_contra! hc
  exact hac.not_ge (s.le_max' c (mem_filter.mpr
    ⟨(mem_grid hn).mpr ⟨ha0.trans hac.le, hcb.le.trans hb1, hc⟩, hcb⟩))

lemma Gap.den_sum (g : Gap n a b) : n < a.den + b.den := by
  have ha : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
  have hb : (0 : ℚ) < b.den := by exact_mod_cast b.den_pos
  have hd : (0 : ℚ) < ↑(a.den + b.den) := by push_cast; positivity
  apply lt_of_lt_of_le _ (quotient_den (a.num + b.num) (by have := a.den_pos; omega))
  apply g.between
  · rw [lt_div_iff₀ hd]
    push_cast
    rw [← Rat.den_mul_eq_num, ← Rat.den_mul_eq_num]
    nlinarith [mul_lt_mul_of_pos_left g.lt hb]
  · rw [div_lt_iff₀ hd]
    push_cast
    rw [← Rat.den_mul_eq_num, ← Rat.den_mul_eq_num]
    nlinarith [mul_lt_mul_of_pos_left g.lt ha]


/- 把直线竖直平移到恰好通过横坐标 i 处的格点。
   整数平移不影响词，故可直接取这个格点的高度为零。 -/

def pin (n : ℕ) (x : ℚ) (i : ℕ) := word n x (-(i : ℚ) * x)

def height (x y : ℚ) (j : ℕ) : ℤ := ⌊(j : ℚ) * x + y⌋

lemma letter (x y : ℚ) (k : Fin n) :
    word n x y k = height x y (k.val + 1) - height x y k.val := by
  simp only [word, height, Nat.cast_add, Nat.cast_one]

lemma pin_height (x : ℚ) (i j : ℕ) :
    height x (-(i : ℚ) * x) j = ⌊((j : ℚ) - i) * x⌋ := by
  rw [height, sub_mul, neg_mul, sub_eq_add_neg]

lemma word_diff {u v : ℚ} (h : word n x y = word n u v) (hi : i ≤ n) (hj : j ≤ n) :
    height x y i - height x y j = height u v i - height u v j := by
  have H : ∀ k ≤ n, height x y k - height u v k = height x y 0 - height u v 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have he := congrFun h ⟨k, hk⟩
      rw [letter, letter] at he
      change height x y (k+1) - height x y k = height u v (k+1) - height u v k at he
      specialize ih (by omega)
      omega
  have := H i hi
  have := H j hj
  omega

lemma exists_pin (n : ℕ) (x y : ℚ) : ∃ i ≤ n, word n x y = pin n x i := by
  let f (j : ℕ) := Int.fract ((j : ℚ) * x + y)
  obtain ⟨i,hi,hm⟩ := exists_min_image (range (n+1)) f ⟨0, by simp⟩
  have he (j : ℕ) (hj : j ≤ n) :
      height x (-(i : ℚ) * x) j = height x y j - height x y i := by
    have hl := hm j (mem_range.mpr (by omega))
    have hu : f j - f i < 1 := sub_lt_iff_lt_add.mpr
      (lt_add_of_lt_of_nonneg (Int.fract_lt_one _) (Int.fract_nonneg _))
    rw [pin_height, Int.floor_eq_iff]
    unfold height
    rw [Int.cast_sub]
    unfold f Int.fract at hl hu
    constructor <;> linarith
  refine ⟨i, by simpa using hi, ?_⟩
  funext k
  rw [pin, letter, letter, he (k.val + 1) k.isLt, he k.val k.isLt.le]
  omega

lemma pin_shift (n i : ℕ) (x : ℚ) : pin n x (i + x.den) = pin n x i := by
  funext k
  have he (j : ℕ) : height x (-((i + x.den : ℕ) : ℚ) * x) j =
      height x (-(i : ℚ) * x) j - x.num := by
    rw [pin_height, pin_height, Nat.cast_add, ← sub_sub, sub_mul, Rat.den_mul_eq_num,
      Int.floor_sub_intCast]
  rw [pin, pin, letter, letter, he, he]
  omega

lemma last_pin (n : ℕ) (x y : ℚ) :
    ∃ i ≤ n, n < i + x.den ∧ word n x y = pin n x i := by
  let s := (range (n + 1)).filter fun i => word n x y = pin n x i
  obtain ⟨i,hi,h⟩ := exists_pin n x y
  have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩⟩
  obtain ⟨hj,he⟩ := mem_filter.mp (s.max'_mem hs)
  refine ⟨s.max' hs, by simpa using hj, ?_, he⟩
  by_contra! hn
  have h' : s.max' hs + x.den ∈ s := mem_filter.mpr
    ⟨mem_range.mpr (by omega), he.trans (pin_shift n _ x).symm⟩
  have := s.le_max' _ h'
  have := x.den_pos
  omega

lemma pin_intercept (n i : ℕ) (x : ℚ) :
    ∃ r : ℕ, r < x.den ∧ pin n x i = word n x ((r : ℚ) / x.den) := by
  let y : ℚ := -(i : ℚ) * x
  let z : ℤ := -(i : ℤ) * x.num - ⌊y⌋ * x.den
  have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hz : (z : ℚ) = Int.fract y * x.den := by
    unfold z Int.fract
    push_cast
    rw [sub_mul, show y * (x.den : ℚ) = -(i : ℚ) * x.num by
      unfold y
      rw [mul_assoc, Rat.mul_den_eq_num]]
  have hz0 : (0 : ℚ) ≤ z := hz.symm ▸ mul_nonneg (Int.fract_nonneg y) hd.le
  have he : (z.toNat : ℚ) = z := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hz0)]
  have hr : (z.toNat : ℚ) < x.den := by
    rw [he,hz]
    exact mul_lt_of_lt_one_left hd (Int.fract_lt_one _)
  refine ⟨z.toNat, by exact_mod_cast hr, ?_⟩
  rw [he, hz, mul_div_cancel_right₀ _ hd.ne']
  change word n x y = word n x (Int.fract y)
  funext k
  simp only [word, Int.fract, ← add_sub_assoc, Int.floor_sub_intCast]
  omega


/- 若 i 是最后一个接触点且 i < a.den，则将斜率从 b 降到 a 时，
   各点的取整值都不变。右侧需要排除 b 端点，左侧需要排除 a 端点。 -/

lemma den_le_of_int {z : ℤ} (hd : 0 < d) (h : (d : ℚ) * x = z) : x.den ≤ d := by
  have he : x = (z : ℚ) / d := by
    rw [eq_div_iff (by positivity : (d : ℚ) ≠ 0), mul_comm]
    exact h
  rw [he]
  exact quotient_den z hd

lemma Gap.floor_right (g : Gap n a b) (hd : 0 < d) (hb : d < b.den) :
    ⌊(d : ℚ) * a⌋ = ⌊(d : ℚ) * b⌋ := by
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  apply le_antisymm (Int.floor_mono (mul_le_mul_of_nonneg_left g.lt.le hd'.le))
  by_contra! h
  let z := ⌊(d : ℚ) * b⌋
  have hl : (d : ℚ) * a < z := Int.floor_lt.mp h
  have hu : (z : ℚ) < d * b := (Int.floor_le _).lt_of_ne fun he =>
    hb.not_ge (den_le_of_int hd he.symm)
  have h1 : a < (z : ℚ) / d := (lt_div_iff₀ hd').mpr (by rwa [mul_comm])
  have h2 : (z : ℚ) / d < b := (div_lt_iff₀ hd').mpr (by rwa [mul_comm])
  exact (g.between _ h1 h2).not_ge ((quotient_den z hd).trans (hb.le.trans g.db))

lemma Gap.floor_left (g : Gap n a b) (hd : 0 < d) (ha : d < a.den) :
    ⌊-(d : ℚ) * a⌋ = ⌊-(d : ℚ) * b⌋ := by
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  apply le_antisymm _ (Int.floor_mono (mul_le_mul_of_nonpos_left g.lt.le (by linarith)))
  by_contra! h
  let z := ⌊-(d : ℚ) * a⌋
  have hu : -(d : ℚ) * b < z := Int.floor_lt.mp h
  have hl : (z : ℚ) < -(d : ℚ) * a := (Int.floor_le _).lt_of_ne fun he =>
    ha.not_ge (den_le_of_int (z := -z) hd (by rw [Int.cast_neg]; linarith))
  have h1 : a < ((-z : ℤ) : ℚ) / d := by
    rw [lt_div_iff₀ hd', Int.cast_neg]
    linarith
  have h2 : ((-z : ℤ) : ℚ) / d < b := by
    rw [div_lt_iff₀ hd', Int.cast_neg]
    linarith
  exact (g.between _ h1 h2).not_ge ((quotient_den (-z) hd).trans (ha.le.trans g.da))

lemma Gap.move (g : Gap n a b) (hi : i < a.den) (hl : n < i + b.den) :
    pin n a i = pin n b i := by
  have he (j : ℕ) (hj : j ≤ n) :
      height a (-(i : ℚ) * a) j = height b (-(i : ℚ) * b) j := by
    rw [pin_height, pin_height]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [← Nat.cast_sub h.le]
      exact g.floor_right (by omega) (by omega)
    · simp
    · rw [show (j : ℚ) - i = -((i - j : ℕ) : ℚ) by rw [Nat.cast_sub h.le]; ring]
      exact g.floor_left (by omega) (by omega)
  funext k
  rw [pin, pin, letter, letter, he (k.val + 1) k.isLt, he k.val k.isLt.le]

/- 若 i ≥ a.den，在 i 前长度为 a.den 的区间至少上升 a.num + 1，
   斜率不大于 a 的任何直线均无法给出同一个词。 -/

lemma Gap.separate (g : Gap n a b) (hi : a.den ≤ i) (hin : i ≤ n)
    (hx : x ≤ a) (y : ℚ) : pin n b i ≠ word n x y := by
  intro he
  have h := word_diff he hin (show i - a.den ≤ n by omega)
  rw [pin_height, pin_height, Nat.cast_sub hi] at h
  have hd : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
  have hb : ⌊((i : ℚ) - a.den - i) * b⌋ < -a.num := by
    rw [Int.floor_lt, Int.cast_neg, ← Rat.den_mul_eq_num]
    linarith [mul_lt_mul_of_pos_left g.lt hd]
  have ha : height x y i - height x y (i - a.den) < a.num + 1 := by
    have hu := Int.floor_le ((i : ℚ) * x + y)
    have hl := Int.lt_floor_add_one (((i - a.den : ℕ) : ℚ) * x + y)
    have H : ((height x y i - height x y (i - a.den) : ℤ) : ℚ) <
        ((a.num + 1 : ℤ) : ℚ) := by
      unfold height
      push_cast
      rw [← Rat.den_mul_eq_num]
      rw [Nat.cast_sub hi] at hl ⊢
      linarith [mul_le_mul_of_nonneg_left hx hd.le]
    exact_mod_cast H
  simp only [sub_self, zero_mul, Int.floor_zero] at h
  omega

lemma pin_order (hi : i ≤ n) (hj : j ≤ n) (hl : n < i + b.den)
    (he : pin n b i = pin n b j) : j ≤ i := by
  by_contra! hij
  have h := word_diff he hj hi
  simp only [pin_height, sub_self, zero_mul, Int.floor_zero, sub_zero, zero_sub] at h
  have h1 := Int.floor_le (((j : ℚ) - i) * b)
  have h2 := Int.floor_le (((i : ℚ) - j) * b)
  rw [h, Int.cast_neg] at h1
  have h3 : ((j - i : ℕ) : ℚ) * b = ((-⌊((i : ℚ) - j) * b⌋ : ℤ) : ℚ) := by
    rw [Nat.cast_sub hij.le, Int.cast_neg]
    linarith
  have := den_le_of_int (by omega : 0 < j - i) h3
  omega


lemma Gap.before (g : Gap n a b) (hx : x < b) (hd : x.den ≤ n) : x ≤ a := by
  by_contra! h
  exact (g.between x h hx).not_ge hd

lemma Gap.after (g : Gap n a b) (hx : a < x) (hd : x.den ≤ n) : b ≤ x := by
  by_contra! h
  exact (g.between x hx h).not_ge hd

lemma Gap.unique {c e : ℚ} (g : Gap n a b) (g' : Gap n c e)
    (hi : a.den ≤ i) (hin : i ≤ n) (hj : c.den ≤ j) (hjn : j ≤ n)
    (he : pin n b i = pin n e j) : a = c ∧ i = j := by
  have hb : b = e := by
    rcases lt_trichotomy b e with h | h | h
    · exact False.elim (g'.separate hj hjn (g'.before h g.db) _ he.symm)
    · exact h
    · exact False.elim (g.separate hi hin (g.before h g'.db) _ he)
  subst e
  refine ⟨le_antisymm (g'.before g.lt g.da) (g.before g'.lt g'.da), ?_⟩
  have := g.den_sum
  have := g'.den_sum
  exact le_antisymm (pin_order hjn hin (by omega) he.symm) (pin_order hin hjn (by omega) he)

/- 先把斜率 1 给出的全 1 词也计入。每个分母为 q 的左端点 a
   对应 q ≤ i ≤ n 的选择。用右端点 b 及接触位置 i 生成词。 -/

lemma pin_one (n i : ℕ) : pin n 1 i = word n 1 0 := by
  obtain ⟨r,hr,h⟩ := pin_intercept n i 1
  have hr0 : r = 0 := by simpa using hr
  simpa [hr0] using h

lemma one_outside (hn : 0 < n) : word n 1 0 ∉ language n := by
  rintro ⟨x,_,hx,hd,r,_,he⟩
  obtain ⟨a,g⟩ := prev_gap (show (1 : ℚ) ∈ grid n from mem_insert_self ..) zero_lt_one hn
  exact g.separate g.da le_rfl (g.before hx hd) _ ((pin_one n n).trans he)

lemma mem_extended (hn : 0 < n) {w : Fin n → ℤ} :
    w ∈ insert (word n 1 0) (language n) ↔
      ∃ x ∈ grid n, 0 < x ∧ ∃ y : ℚ, w = word n x y := by
  constructor
  · rintro (rfl | ⟨x,h0,h1,hd,r,_,he⟩)
    · exact ⟨1,mem_insert_self ..,zero_lt_one,0,rfl⟩
    · exact ⟨x,(mem_grid hn).mpr ⟨h0.le,h1.le,hd⟩,h0,_,he⟩
  · rintro ⟨x,hx,h0,y,rfl⟩
    obtain ⟨_,h1,hd⟩ := (mem_grid hn).mp hx
    obtain ⟨i,_,he⟩ := exists_pin n x y
    rcases h1.eq_or_lt with rfl | hlt
    · exact Or.inl (he.trans (pin_one n i))
    · obtain ⟨r,hr,hr'⟩ := pin_intercept n i x
      exact Or.inr ⟨x,h0,hlt,hd,r,hr,he.trans hr'⟩

lemma representation (hn : 0 < n) {w : Fin n → ℤ}
    (hw : w ∈ insert (word n 1 0) (language n)) :
    ∃ a b : ℚ, ∃ i : ℕ, Gap n a b ∧ a.den ≤ i ∧ i ≤ n ∧ pin n b i = w := by
  classical
  let s := (grid n).filter fun x => 0 < x ∧ ∃ y : ℚ, w = word n x y
  obtain ⟨x,hx,hx0,hy⟩ := (mem_extended hn).mp hw
  have hs : s.Nonempty := ⟨x, mem_filter.mpr ⟨hx,hx0,hy⟩⟩
  let b := s.min' hs
  obtain ⟨hb,hb0,y,he⟩ := mem_filter.mp (show b ∈ s from s.min'_mem hs)
  obtain ⟨a,g⟩ := prev_gap hb hb0 hn
  obtain ⟨i,hi,hl,hp⟩ := last_pin n b y
  refine ⟨a,b,i,g,?_,hi,(he.trans hp).symm⟩
  by_contra! hia
  have ha : 0 < a := by
    apply g.left.lt_of_ne
    intro h
    have hd : a.den = 1 := by rw [← h]; rfl
    have := g.db
    omega
  have hm : a ∈ s := mem_filter.mpr
    ⟨(mem_grid hn).mpr ⟨ha.le, g.lt.le.trans g.right, g.da⟩,ha,
      -(i : ℚ) * a, (he.trans hp).trans (g.move hia hl).symm⟩
  exact g.lt.not_ge (s.min'_le _ hm)

noncomputable def rightEnd (p : ↥(choices n)) : ℚ :=
  (next_gap (n := n) (a := p.val.1) (mem_sigma.mp p.property).1).choose

lemma right_gap (p : ↥(choices n)) : Gap n p.val.1 (rightEnd p) :=
  (next_gap (n := n) (a := p.val.1) (mem_sigma.mp p.property).1).choose_spec

noncomputable def encode (p : ↥(choices n)) : Fin n → ℤ :=
  pin n (rightEnd p) p.val.2

lemma encode_injective (n : ℕ) : Function.Injective (encode (n := n)) := by
  intro p r he
  obtain ⟨hp,hpn⟩ := mem_Icc.mp (mem_sigma.mp p.property).2
  obtain ⟨hr,hrn⟩ := mem_Icc.mp (mem_sigma.mp r.property).2
  obtain ⟨ha,hi⟩ := (right_gap p).unique (right_gap r) hp hpn hr hrn he
  exact Subtype.ext (Sigma.ext ha (heq_of_eq hi))

lemma encode_range (hn : 0 < n) :
    Set.range (encode (n := n)) = insert (word n 1 0) (language n) := by
  ext w
  constructor
  · rintro ⟨p,rfl⟩
    have g := right_gap p
    have hb := g.left.trans_lt g.lt
    exact (mem_extended hn).mpr ⟨rightEnd p, (mem_grid hn).mpr
      ⟨hb.le,g.right,g.db⟩,hb,-(p.val.2 : ℚ) * rightEnd p,rfl⟩
  · intro hw
    obtain ⟨a,b,i,g,hi,hin,he⟩ := representation hn hw
    let p : ↥(choices n) := ⟨⟨a,i⟩, mem_sigma.mpr
      ⟨mem_lefts.mpr ⟨g.left, g.lt.trans_le g.right, g.da⟩, mem_Icc.mpr ⟨hi,hin⟩⟩⟩
    have g' : Gap n a (rightEnd p) := right_gap p
    have hb : rightEnd p = b :=
      le_antisymm (g'.after g.lt g.db) (g.after g'.lt g'.db)
    refine ⟨p, ?_⟩
    rw [encode, hb]
    exact he

end OMA.S_oeis_a005819_c2

open OMA.S_oeis_a005819_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a005819_c2.main := by
  intro n hn
  have hn' : 0 < n := by omega
  have hf : (language n).Finite := by
    apply (Set.finite_range (encode (n := n))).subset
    rw [encode_range hn']
    exact Set.subset_insert _ _
  rw [← Set.ncard_insert_of_notMem (one_outside hn') hf, ← encode_range hn',
    Set.ncard_range_of_injective (encode_injective n), Nat.card_eq_fintype_card,
    Fintype.card_coe, choices_card]

