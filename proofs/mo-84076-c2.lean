import OMAStatements.S_mo_84076_c2

open Filter Topology

namespace OMA.S_mo_84076_c2

lemma HasLineIntegral.unique {f : ℝ → ℤ} {u v : ℤ}
    (hu : HasLineIntegral f u) (hv : HasLineIntegral f v) : u = v := by
  obtain ⟨s, hs, ht⟩ := (hu.and hv).exists
  obtain ⟨b, hb, hc⟩ := (hs.2.and ht.2).exists
  obtain ⟨ε, he, hd⟩ := (hb.and hc).exists
  exact he.symm.trans hd

lemma HasLineIntegral.sub {f g : ℝ → ℤ} {u v : ℤ}
    (hu : HasLineIntegral f u) (hv : HasLineIntegral g v) :
    HasLineIntegral (fun t => f t - g t) (u - v) := by
  filter_upwards [hu, hv] with s hs ht
  refine ⟨fun x y h => congrArg₂ (· - ·) (hs.1 x y h) (ht.1 x y h), ?_⟩
  filter_upwards [hs.2, ht.2] with b hb hc
  filter_upwards [hb, hc] with ε he hd
  rw [← he, ← hd]
  simp only [Finset.sum_sub_distrib]
  ring

lemma line_const (c : ℤ) : HasLineIntegral (fun _ => c) (-c) := by
  simp [HasLineIntegral]

lemma line_le (c : ℝ) : HasLineIntegral (fun x => if x ≤ c then 1 else 0) 0 := by
  filter_upwards [eventually_finset_mem_atTop c] with s hs
  refine ⟨fun x y h => by simp [(h c hs).1], ?_⟩
  filter_upwards [eventually_le_atBot c] with b hb
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ s,
      (if x ≤ c then (1 : ℤ) else 0) - (if x + ε ≤ c then 1 else 0) =
      if x = c then 1 else 0 := by
    rw [eventually_all_finset]
    intro x _
    rcases lt_trichotomy x c with hx | rfl | hx
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hx))] with ε he
      have he' : ε < c - x := he
      simp [hx.le, hx.ne, show x + ε ≤ c by linarith]
    · filter_upwards [self_mem_nhdsWithin] with ε he
      have he' : 0 < ε := he
      simp [he'.not_ge]
    · filter_upwards [self_mem_nhdsWithin] with ε he
      have he' : 0 < ε := he
      simp [hx.not_ge, hx.ne', show ¬ x + ε ≤ c by linarith]
  filter_upwards [h] with ε he
  rw [Finset.sum_congr rfl he]
  simp [hs, hb]

lemma line_ge (c : ℝ) : HasLineIntegral (fun x => if c ≤ x then 1 else 0) 0 := by
  filter_upwards [eventually_finset_mem_atTop c] with s hs
  refine ⟨fun x y h => by simp [(h c hs).2], ?_⟩
  filter_upwards [eventually_lt_atBot c] with b hb
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ s,
      (if c ≤ x then (1 : ℤ) else 0) - (if c ≤ x + ε then 1 else 0) = 0 := by
    rw [eventually_all_finset]
    intro x _
    rcases lt_or_ge x c with hx | hx
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hx))] with ε he
      have he' : ε < c - x := he
      simp [hx.not_ge, show ¬ c ≤ x + ε by linarith]
    · filter_upwards [self_mem_nhdsWithin] with ε he
      have he' : 0 < ε := he
      simp [hx, show c ≤ x + ε by linarith]
  filter_upwards [h] with ε he
  rw [Finset.sum_eq_zero he]
  simp [hb.not_ge]

lemma HasLineIntegral.add {f g : ℝ → ℤ} {u v : ℤ}
    (hu : HasLineIntegral f u) (hv : HasLineIntegral g v) :
    HasLineIntegral (fun t => f t + g t) (u + v) := by
  simpa using hu.sub ((line_const 0).sub hv)

lemma HasEulerIntegral.unique {n : ℕ} {f : (Fin n → ℝ) → ℤ} {u v : ℤ}
    (hu : HasEulerIntegral n f u) (hv : HasEulerIntegral n f v) : u = v := by
  induction n generalizing u v with
  | zero => exact Eq.trans (Eq.symm hu) hv
  | succ n ih =>
    obtain ⟨g, hg, hgu⟩ := hu
    obtain ⟨k, hk, hkv⟩ := hv
    have e : g = k := funext fun y => (hg y).unique (hk y)
    subst k
    exact ih hgu hkv

lemma HasEulerIntegral.sub {n : ℕ} {f g : (Fin n → ℝ) → ℤ} {u v : ℤ}
    (hu : HasEulerIntegral n f u) (hv : HasEulerIntegral n g v) :
    HasEulerIntegral n (fun x => f x - g x) (u - v) := by
  induction n generalizing u v with
  | zero => exact congrArg₂ (· - ·) (show f 0 = u from hu) (show g 0 = v from hv)
  | succ n ih =>
    obtain ⟨a, ha, hau⟩ := hu
    obtain ⟨b, hb, hbv⟩ := hv
    exact ⟨fun y => a y - b y, fun y => (ha y).sub (hb y), ih hau hbv⟩

lemma integral_const (n : ℕ) (c : ℤ) :
    HasEulerIntegral n (fun _ => c) ((-1) ^ n * c) := by
  induction n generalizing c with
  | zero => simp [HasEulerIntegral]
  | succ n ih =>
    refine ⟨fun _ => -c, fun _ => line_const c, ?_⟩
    simpa [pow_succ] using ih (-c)

/- 在三个单调区间上分别求出三次函数的截点。 -/
noncomputable def p (x : ℝ) := x ^ 3 - x
noncomputable def crit := Real.sqrt (1 / 3)
noncomputable def height := 2 * crit / 3

lemma crit_pos : 0 < crit := by unfold crit; positivity

lemma crit_sq : crit ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)

lemma height_pos : 0 < height := by unfold height; have := crit_pos; positivity

lemma p_neg (x : ℝ) : p (-x) = -p x := by unfold p; ring

lemma p_crit : p crit = -height := by
  unfold p height
  rw [pow_succ, crit_sq]
  ring

lemma p_neg_crit : p (-crit) = height := by rw [p_neg, p_crit, neg_neg]

lemma p_right : StrictMonoOn p (Set.Ici crit) := by
  intro x hx y hy hxy
  change crit ≤ x at hx
  change crit ≤ y at hy
  have hc := crit_pos
  have h : 0 < y ^ 2 + x * y + x ^ 2 - 1 := by
    nlinarith only [crit_sq, sq_pos_of_ne_zero (sub_ne_zero.mpr hxy.ne),
      mul_nonneg (sub_nonneg.mpr hx) hc.le, mul_nonneg (sub_nonneg.mpr hy) hc.le,
      sq_nonneg (x - crit), sq_nonneg (y - crit), mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  unfold p
  nlinarith only [mul_pos (sub_pos.mpr hxy) h]

lemma p_left : StrictMonoOn p (Set.Iic (-crit)) := by
  intro x hx y hy hxy
  change x ≤ -crit at hx
  change y ≤ -crit at hy
  have h := p_right (show -y ∈ Set.Ici crit from le_neg.mp hy)
    (show -x ∈ Set.Ici crit from le_neg.mp hx) (neg_lt_neg hxy)
  rwa [p_neg, p_neg, neg_lt_neg_iff] at h

lemma p_middle : StrictAntiOn p (Set.Icc (-crit) crit) := by
  intro x hx y hy hxy
  have h : 0 < 1 - (y ^ 2 + x * y + x ^ 2) := by
    nlinarith only [crit_sq, sq_pos_of_ne_zero (sub_ne_zero.mpr hxy.ne),
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1),
      mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)]
  unfold p
  nlinarith only [mul_pos (sub_pos.mpr hxy) h]

lemma p_cont : Continuous p := by unfold p; fun_prop

lemma root_right (t : ℝ) (h : -height ≤ t) : ∃ r : ℝ, crit ≤ r ∧ p r = t := by
  let b := |t| + 2
  have hb : 2 ≤ b := by dsimp [b]; linarith [abs_nonneg t]
  have hcb : crit ≤ b := by nlinarith [crit_sq]
  have htb : t ≤ b := by dsimp [b]; linarith [le_abs_self t]
  have hp : b ≤ p b := by
    unfold p
    nlinarith only [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ b ^ 2 - 2 by nlinarith)]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hcb p_cont.continuousOn
    (show t ∈ Set.Icc (p crit) (p b) from ⟨by rwa [p_crit], htb.trans hp⟩)
  exact ⟨r, hr.1, he⟩

lemma root_left (t : ℝ) (h : t ≤ height) : ∃ l : ℝ, l ≤ -crit ∧ p l = t := by
  obtain ⟨r, hr, he⟩ := root_right (-t) (neg_le_neg h)
  exact ⟨-r, neg_le_neg hr, by rw [p_neg, he, neg_neg]⟩

lemma p_upper {x : ℝ} (hx : x ≤ crit) : p x ≤ height := by
  rw [← p_neg_crit]
  rcases le_total x (-crit) with h | h
  · exact p_left.monotoneOn h (Set.mem_Iic.mpr le_rfl) h
  · exact p_middle.antitoneOn ⟨le_rfl, h.trans hx⟩ ⟨h, hx⟩ h

lemma p_lower {x : ℝ} (hx : -crit ≤ x) : -height ≤ p x := by
  have h := p_upper (show -x ≤ crit by linarith)
  rwa [p_neg, neg_le] at h

noncomputable def flag (x t : ℝ) : ℤ := if x ≤ t then 1 else 0

lemma oriented_le {σ : ℝ → ℝ} (hs : σ = id ∨ σ = Neg.neg) (c : ℝ) :
    HasLineIntegral (fun x => flag (σ x) c) 0 := by
  rcases hs with rfl | rfl
  · exact line_le c
  · simpa [flag, neg_le] using line_ge (-c)

lemma oriented_ge {σ : ℝ → ℝ} (hs : σ = id ∨ σ = Neg.neg) (c : ℝ) :
    HasLineIntegral (fun x => flag c (σ x)) 0 := by
  rcases hs with rfl | rfl
  · exact line_ge c
  · simpa [flag, le_neg] using line_le (-c)

lemma low_cut {t : ℝ} (h : t < -height) :
    ∃ l, ∀ x, p x ≤ t ↔ x ≤ l := by
  obtain ⟨l, hl, el⟩ := root_left t (by linarith [height_pos])
  refine ⟨l, fun x => ?_⟩
  rcases le_or_gt x (-crit) with hx | hx
  · rw [← el]
    exact p_left.le_iff_le hx hl
  · exact iff_of_false (not_le.mpr (h.trans_le (p_lower hx.le))) (not_le.mpr (hl.trans_lt hx))

lemma high_cut {t : ℝ} (h : height ≤ t) :
    ∃ r, ∀ x, p x ≤ t ↔ x ≤ r := by
  obtain ⟨r, hr, er⟩ := root_right t (by linarith [height_pos])
  refine ⟨r, fun x => ?_⟩
  rcases le_total crit x with hx | hx
  · rw [← er]
    exact p_right.le_iff_le hx hr
  · exact iff_of_true ((p_upper hx).trans h) (hx.trans hr)

/-- 临界值之间的次水平集由左闭射线和一个不相交的紧区间组成。 -/
lemma middle_cut {t : ℝ} (ha : -height ≤ t) (hb : t < height) :
    ∃ l d r, ∀ x, flag (p x) t = flag x l + flag d x + flag x r - 1 := by
  obtain ⟨l, hl, el⟩ := root_left t hb.le
  obtain ⟨r, hr, er⟩ := root_right t ha
  obtain ⟨d, hd, ed⟩ := intermediate_value_Icc' (show -crit ≤ crit by linarith [crit_pos])
    p_cont.continuousOn (show t ∈ Set.Icc (p crit) (p (-crit)) by
      rw [p_crit, p_neg_crit]; exact ⟨ha, hb.le⟩)
  have hlt : l < -crit := hl.lt_of_ne (by
    intro e; rw [e, p_neg_crit] at el; exact hb.ne el.symm)
  have hdt : -crit < d := hd.1.lt_of_ne (by
    intro e; rw [← e, p_neg_crit] at ed; exact hb.ne ed.symm)
  refine ⟨l, d, r, fun x => ?_⟩
  unfold flag
  rcases le_or_gt x (-crit) with hx | hx
  · have eq : p x ≤ t ↔ x ≤ l := by rw [← el]; exact p_left.le_iff_le hx hl
    rw [if_congr eq rfl rfl, if_neg (hx.trans_lt hdt).not_ge,
        if_pos (hx.trans (hd.1.trans (hd.2.trans hr)))]
    ring
  · rw [if_neg (hlt.trans hx).not_ge]
    rcases le_total x crit with hc | hc
    · have eq : p x ≤ t ↔ d ≤ x := by
        rw [← ed]
        exact p_middle.le_iff_ge ⟨hx.le, hc⟩ hd
      rw [if_congr eq rfl rfl, if_pos (hc.trans hr)]
      ring
    · have eq : p x ≤ t ↔ x ≤ r := by rw [← er]; exact p_right.le_iff_le hc hr
      rw [if_congr eq rfl rfl, if_pos (hd.2.trans hc)]
      ring

lemma line_cubic {σ : ℝ → ℝ} (hs : σ = id ∨ σ = Neg.neg) (t : ℝ) :
    HasLineIntegral (fun x => flag (p (σ x)) t) (flag (-height) t - flag height t) := by
  rcases lt_or_ge t (-height) with ha | ha
  · obtain ⟨l, hl⟩ := low_cut ha
    have hb : t < height := by linarith [height_pos]
    simp only [flag, hl, if_neg ha.not_ge, if_neg hb.not_ge, sub_zero]
    exact oriented_le hs l
  rcases lt_or_ge t height with hb | hb
  · obtain ⟨l, d, r, he⟩ := middle_cut ha hb
    have h := (((oriented_le hs l).add (oriented_ge hs d)).add
      (oriented_le hs r)).sub (line_const 1)
    simp only [he]
    simpa [flag, ha, hb.not_ge] using h
  · obtain ⟨r, hr⟩ := high_cut hb
    simp only [flag, hr, if_pos ha, if_pos hb, sub_self]
    exact oriented_le hs r

/- 选取与临界值交错的阈值。消去一个坐标把阈值分别平移 ±height，
从而只需对相邻两项作差。 -/
noncomputable def level (n : ℕ) (k : ℤ) : ℝ :=
  (2 * (k : ℝ) + 1 - (n : ℝ)) * height

def coeff : ℕ → ℤ → ℤ
  | 0, k => if 0 ≤ k then 1 else 0
  | n + 1, k => if k < 0 then 0 else (-1 : ℤ) ^ k.toNat * (n.choose k.toNat : ℤ)

lemma coeff_step (n : ℕ) (k : ℤ) : coeff (n + 1) k = coeff n k - coeff n (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk' : k - 1 < 0 := by omega
    cases n <;> simp [coeff, hk, hk', hk.not_ge, show k < 1 by omega]
  · cases n <;> norm_num [coeff]
  · let j := (k - 1).toNat
    have he : k.toNat = j + 1 := by unfold j; omega
    have h0 : 0 ≤ k - 1 := by omega
    cases n with
    | zero =>
      simp [coeff, hk.le, hk.not_gt, show 1 ≤ k by omega, he, Nat.choose_zero_succ]
    | succ n =>
      simp only [coeff, if_neg hk.not_gt, if_neg h0.not_gt, he, Nat.choose_succ_succ',
        Nat.cast_add, pow_succ]
      change (-1 : ℤ) ^ j * (-1) * ((n.choose j : ℤ) + (n.choose (j + 1) : ℤ)) =
        (-1 : ℤ) ^ j * (-1) * (n.choose (j + 1) : ℤ) - (-1 : ℤ) ^ j * (n.choose j : ℤ)
      ring

lemma level_zero (k : ℤ) : flag 0 (level 0 k) = coeff 0 k := by
  have hp := height_pos
  by_cases h : 0 ≤ k
  · have h' : 0 ≤ (k : ℝ) := by exact_mod_cast h
    have he : 0 ≤ level 0 k := by unfold level; push_cast; exact mul_nonneg (by linarith) hp.le
    simp [flag, he, coeff, h]
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have he : level 0 k < 0 := by
      unfold level
      push_cast
      exact mul_neg_of_neg_of_pos (by linarith) hp
    simp [flag, he.not_ge, coeff, h]

noncomputable def total {n : ℕ} (σ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, p (σ (x i))

lemma fiber {σ : ℝ → ℝ} (hs : σ = id ∨ σ = Neg.neg)
    {n : ℕ} (k : ℤ) (y : Fin n → ℝ) :
    HasLineIntegral (fun x => flag (total σ (Fin.cons x y)) (level (n + 1) k))
      (flag (total σ y) (level n k) - flag (total σ y) (level n (k - 1))) := by
  have e1 : -height ≤ level (n + 1) k - total σ y ↔ total σ y ≤ level n k := by
    unfold level
    push_cast
    constructor <;> intro h <;> linarith
  have e2 : height ≤ level (n + 1) k - total σ y ↔ total σ y ≤ level n (k - 1) := by
    unfold level
    push_cast
    constructor <;> intro h <;> linarith
  have et (x : ℝ) : total σ (Fin.cons x y) = p (σ x) + total σ y := by
    simp only [total, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simpa only [flag, et, ← le_sub_iff_add_le, e1, e2] using
    line_cubic hs (level (n + 1) k - total σ y)

lemma sublevel {σ : ℝ → ℝ} (hs : σ = id ∨ σ = Neg.neg) (n : ℕ) (k : ℤ) :
    HasEulerIntegral n (fun x => flag (total σ x) (level n k)) (coeff n k) := by
  induction n generalizing k with
  | zero => simpa [HasEulerIntegral, total] using level_zero k
  | succ n ih =>
    rw [coeff_step]
    exact ⟨_, fiber hs k, (ih k).sub (ih (k - 1))⟩

lemma sublevel_at_zero {σ : ℝ → ℝ} (hs : σ = id ∨ σ = Neg.neg) (m : ℕ) :
    HasEulerIntegral (2 * m + 1) (fun x => flag (total σ x) 0)
      ((-1 : ℤ) ^ m * ((2 * m).choose m : ℤ)) := by
  have he : level (2 * m + 1) m = 0 := by unfold level; push_cast; ring
  simpa [he, coeff, show ¬ (m : ℤ) < 0 by omega] using sublevel hs (2 * m + 1) m

/- 用相反方向的两个次水平集作容斥。 -/
lemma indicator_eq (n : ℕ) :
    (cubic n).indicator (fun _ => (1 : ℤ)) = fun x =>
      flag (total id x) 0 - (1 - flag (total Neg.neg x) 0) := by
  classical
  funext x
  have h : total Neg.neg x = -total id x := by
    simp [total, p_neg, Finset.sum_neg_distrib]
  have e : x ∈ cubic n ↔ total id x = 0 := Iff.rfl
  simp only [Set.indicator, h, e]
  rcases lt_trichotomy (total id x) 0 with hx | hx | hx
  · simp [flag, hx.le, hx.ne, hx.not_ge]
  · simp [flag, hx]
  · simp [flag, hx.le, hx.ne', hx.not_ge]

lemma cubic_integral (m : ℕ) : HasEulerChar (cubic (2 * m + 1))
    (1 + 2 * (-1 : ℤ) ^ m * ((2 * m).choose m : ℤ)) := by
  unfold HasEulerChar
  rw [indicator_eq]
  have h := (sublevel_at_zero (σ := id) (Or.inl rfl) m).sub
    ((integral_const (2 * m + 1) 1).sub (sublevel_at_zero (σ := Neg.neg) (Or.inr rfl) m))
  have he : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [he] at h
  convert h using 1
  ring

/- 临界点处，每一项为 ±height，因此奇数项的和不可能为零。 -/
lemma critical_value {x : ℝ} (h : 3 * x ^ 2 - 1 = 0) :
    p x = height ∨ p x = -height := by
  have he : (x - crit) * (x + crit) = 0 := by nlinarith [crit_sq]
  rcases mul_eq_zero.mp he with h₁ | h₂
  · exact Or.inr (by rw [sub_eq_zero.mp h₁, p_crit])
  · exact Or.inl (by rw [show x = -crit by linarith, p_neg_crit])

lemma critical_sum {n : ℕ} (x : Fin n → ℝ) (h : ∀ i, 3 * x i ^ 2 - 1 = 0) :
    ∃ k : ℤ, (∑ i, p (x i)) = (2 * (k : ℝ) - n) * height := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (fun i => x i.succ) (fun i => h i.succ)
    rw [Fin.sum_univ_succ, hk]
    rcases critical_value (h 0) with he | he
    · refine ⟨k + 1, ?_⟩
      rw [he]
      push_cast
      ring
    · refine ⟨k, ?_⟩
      rw [he]
      push_cast
      ring

lemma regular (m : ℕ) (x : Fin (2 * m + 1) → ℝ) (hx : x ∈ cubic (2 * m + 1)) :
    ∃ i, 3 * x i ^ 2 - 1 ≠ 0 := by
  by_contra! h
  obtain ⟨k, hk⟩ := critical_sum x h
  change ∑ i, p (x i) = 0 at hx
  rw [hk] at hx
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right height_pos.ne')
  have he' : 2 * k = (↑(2 * m + 1 : ℕ) : ℤ) := by exact_mod_cast he
  omega

lemma central_bound (m : ℕ) : 2 ^ m ≤ Nat.centralBinom m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ]
    calc
      _ = 2 * (m + 1) * 2 ^ m := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := by gcongr; omega

lemma growth (m : ℕ) :
    (2 : ℤ) ^ m ≤ |1 + 2 * (-1 : ℤ) ^ m * ((2 * m).choose m : ℤ)| := by
  have hb : (2 : ℤ) ^ m ≤ ((2 * m).choose m : ℤ) := by
    exact_mod_cast central_bound m
  have hp : (0 : ℤ) < 2 ^ m := by positivity
  have hh := abs_add_le (-1) (1 + 2 * (-1 : ℤ) ^ m * ((2 * m).choose m : ℤ))
  rw [← add_assoc, neg_add_cancel, zero_add] at hh
  simp [abs_mul, abs_pow] at hh
  omega

end OMA.S_mo_84076_c2

open OMA.S_mo_84076_c2

theorem OMA.solution : type_of% @OMA.S_mo_84076_c2.main := by
  intro m
  have hm := cubic_integral m
  refine ⟨regular m, fun z => ⟨fun hz => HasEulerIntegral.unique hz hm, ?_⟩, ?_⟩
  · rintro rfl
    exact hm
  · intro z hz
    rw [HasEulerIntegral.unique hz hm]
    exact growth m
