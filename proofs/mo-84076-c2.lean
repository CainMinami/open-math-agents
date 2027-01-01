import OMAStatements.S_mo_84076_c2

namespace OMA.S_mo_84076_c2

open Filter Topology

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
  simp [← he, ← hd]
  ring

noncomputable def flag (x t : ℝ) : ℤ := if x ≤ t then 1 else 0

lemma line_flags (c : ℝ) (u v w : ℤ) :
    HasLineIntegral (fun x => u * flag x c + v * flag c x + w) (-w) := by
  filter_upwards [eventually_finset_mem_atTop c] with s hs
  refine ⟨fun x y h => by simp only [flag, h c hs], ?_⟩
  filter_upwards [eventually_lt_atBot c] with b hb
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ s,
      (u * flag x c + v * flag c x + w) - (u * flag (x + ε) c + v * flag c (x + ε) + w) =
      if x = c then u else 0 := by
    rw [eventually_all_finset]
    intro x _
    rcases lt_or_ge x c with hx | hx
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx)] with ε he
      have : x + ε < c := by linarith [he.2]
      simp [flag, hx.le, hx.ne, hx.not_ge, this.le, this.not_ge]
    · filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
      have : c < x + ε := by linarith
      simp [flag, hx, hx.ge_iff_eq', this.le, this.not_ge]
  filter_upwards [h] with ε he
  rw [Finset.sum_congr rfl he]
  simp [flag, hs, hb.le, hb.not_ge]

lemma line_oriented {σ : ℝ → ℝ} (hs : σ = id ∨ σ = Neg.neg) (c : ℝ) (u v w : ℤ) :
    HasLineIntegral (fun x => u * flag (σ x) c + v * flag c (σ x) + w) (-w) := by
  rcases hs with rfl | rfl
  · exact line_flags c u v w
  · simpa only [flag, neg_le (b := c), le_neg (a := c), add_comm (u * _)] using line_flags (-c) v u w

lemma HasEulerIntegral.unique {n : ℕ} {f : (Fin n → ℝ) → ℤ} {u v : ℤ}
    (hu : HasEulerIntegral n f u) (hv : HasEulerIntegral n f v) : u = v := by
  induction n generalizing u v with
  | zero => exact hu.symm.trans hv
  | succ n ih =>
    obtain ⟨g, hg, hgu⟩ := hu
    obtain ⟨k, hk, hkv⟩ := hv
    exact ih hgu (funext (fun y => (hg y).unique (hk y)) ▸ hkv)

lemma HasEulerIntegral.sub {n : ℕ} {f g : (Fin n → ℝ) → ℤ} {u v : ℤ}
    (hu : HasEulerIntegral n f u) (hv : HasEulerIntegral n g v) :
    HasEulerIntegral n (fun x => f x - g x) (u - v) := by
  induction n generalizing u v with
  | zero => exact congrArg₂ (· - ·) hu hv
  | succ n ih =>
    obtain ⟨a, ha, hau⟩ := hu
    obtain ⟨b, hb, hbv⟩ := hv
    exact ⟨fun y => a y - b y, fun y => (ha y).sub (hb y), ih hau hbv⟩

lemma integral_const (n : ℕ) (c : ℤ) :
    HasEulerIntegral n (fun _ => c) ((-1) ^ n * c) := by
  induction n generalizing c with
  | zero => simp [HasEulerIntegral]
  | succ n ih =>
    exact ⟨fun _ => -c, fun _ => by simpa using line_flags 0 0 0 c, by simpa [pow_succ] using ih (-c)⟩

/- 由三次式的一个根作因式分解，从而得到全部截点。 -/
noncomputable def p (x : ℝ) := x ^ 3 - x
noncomputable def crit := Real.sqrt (1 / 3)
noncomputable def height := 2 * crit / 3

lemma crit_pos : 0 < crit := by unfold crit; positivity

lemma crit_sq : crit ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)

lemma height_pos : 0 < height := by unfold height; have := crit_pos; positivity

lemma p_neg (x : ℝ) : p (-x) = -p x := by unfold p; ring

lemma p_crit : p crit = -height := by
  unfold p height
  linear_combination crit * crit_sq

lemma sub_height (r : ℝ) : p r - height = (r + crit) ^ 2 * (r - 2 * crit) := by
  unfold p height
  linear_combination (3 * r + 2 * crit) * crit_sq

lemma root_right (t : ℝ) (h : -height ≤ t) : ∃ r : ℝ, crit ≤ r ∧ p r = t := by
  have h1 : crit ≤ |t| + 2 := by nlinarith [crit_sq, abs_nonneg t]
  have h2 : t ≤ p (|t| + 2) := by
    unfold p
    nlinarith [le_abs_self t, abs_nonneg t, pow_nonneg (abs_nonneg t) 3]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc h1 (by unfold p; fun_prop : Continuous p).continuousOn
    ⟨p_crit.trans_le h, h2⟩
  exact ⟨r, hr.1, he⟩

lemma sign_iff {x r q : ℝ} (h : x ≤ r → 0 ≤ q) (h' : r < x → 0 < q) :
    (x - r) * q ≤ 0 ↔ x ≤ r := by
  rcases le_or_gt x r with hx | hx
  · exact iff_of_true (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (h hx)) hx
  · exact iff_of_false (mul_pos (sub_pos.mpr hx) (h' hx)).not_ge hx.not_ge

/-- 临界值之间的次水平集由左闭射线和一个不相交的紧区间组成。 -/
lemma cut_middle {r : ℝ} (hr : crit ≤ r) (h : 3 * r ^ 2 < 4) :
    ∃ l d, ∀ x, flag (p x) (p r) = flag x l + flag d x + flag x r - 1 := by
  obtain ⟨s, hs, es⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 4 - 3 * r ^ 2 :=
    ⟨_, Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  have hc := crit_pos
  have hd : s ≤ 3 * r := (abs_le_of_sq_le_sq' (by nlinarith [crit_sq]) (by linarith)).2
  refine ⟨(-r - s) / 2, (-r + s) / 2, fun x => ?_⟩
  have key : p x - p r = (x - (-r - s) / 2) * (x - (-r + s) / 2) * (x - r) := by
    unfold p
    linear_combination (x - r) / 4 * es
  unfold flag
  rcases lt_or_ge x ((-r + s) / 2) with h1 | h1
  · have h2 : p x ≤ p r ↔ x ≤ (-r - s) / 2 := by
      have : 0 < (x - (-r + s) / 2) * (x - r) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      rw [← sub_nonpos, key, mul_assoc]
      exact sign_iff (fun _ => this.le) fun _ => this
    simp [h2, h1.not_ge, show x ≤ r by linarith]
  · have h2 : p x ≤ p r ↔ x ≤ r := by
      rw [← sub_nonpos, key, mul_comm]
      exact sign_iff (fun _ => mul_nonneg (by linarith) (by linarith))
        fun _ => mul_pos (by linarith) (by linarith)
    simp [h2, h1, show ¬ x ≤ (-r - s) / 2 by linarith]

lemma line_cubic {σ : ℝ → ℝ} (hs : σ = id ∨ σ = Neg.neg) (t : ℝ) :
    HasLineIntegral (fun x => flag (p (σ x)) t) (flag (-height) t - flag height t) := by
  have hc := crit_pos
  have hh := height_pos
  have outer (c : ℝ) (ec : p c = t) (h : 4 ≤ 3 * c ^ 2)
      (h' : ∀ x, c < x → 0 < x ^ 2 + c * x + c ^ 2 - 1) (ht : -height ≤ t ↔ height ≤ t) :
      HasLineIntegral (fun x => flag (p (σ x)) t) (flag (-height) t - flag height t) := by
    subst ec
    have e (x) : p x ≤ p c ↔ x ≤ c := by
      rw [← sub_nonpos, show p x - p c = (x - c) * (x ^ 2 + c * x + c ^ 2 - 1) by unfold p; ring]
      exact sign_iff (fun _ => by nlinarith [sq_nonneg (2 * x + c)]) (h' x)
    simpa [flag, e, ht] using line_oriented hs c 1 0 0
  rcases lt_or_ge t (-height) with ha | ha
  · obtain ⟨r, hr, er⟩ := root_right (-t) (by linarith)
    have : 2 * crit < r := sub_pos.mp <| pos_of_mul_pos_right
      (b := r - 2 * crit) (by rw [← sub_height]; linarith) (sq_nonneg (r + crit))
    have h4 : 4 < 3 * r ^ 2 := by nlinarith [crit_sq]
    exact outer (-r) (by rw [p_neg, er, neg_neg]) (by rw [neg_sq]; exact h4.le)
      (fun x _ => by nlinarith [sq_nonneg (2 * x - r)]) (iff_of_false ha.not_ge (by linarith))
  obtain ⟨r, hr, er⟩ := root_right t ha
  have e := sub_height r
  rw [er] at e
  rcases lt_or_ge r (2 * crit) with h2 | h2
  · have hb : t < height :=
      sub_neg.mp (e ▸ mul_neg_of_pos_of_neg (pow_pos (by linarith) 2) (sub_neg.mpr h2))
    obtain ⟨l, d, h⟩ := cut_middle hr (by nlinarith [crit_sq])
    convert ((line_oriented hs l 1 0 0).sub (line_oriented hs d 0 (-1) 0)).sub
      (line_oriented hs r (-1) 0 1) using 1
    · funext x
      rw [← er, h]
      ring
    · simp [flag, ha, hb.not_ge]
  · have hb : height ≤ t := sub_nonneg.mp (e ▸ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h2))
    exact outer r er (by nlinarith [crit_sq]) (fun x _ => by nlinarith [crit_sq]) (iff_of_true ha hb)

/- 选取与临界值交错的阈值。消去一个坐标把阈值分别平移 ±height，
从而只需对相邻两项作差。 -/
noncomputable def level (n : ℕ) (k : ℤ) : ℝ :=
  (2 * (k : ℝ) + 1 - (n : ℝ)) * height

def coeff : ℕ → ℤ → ℤ
  | 0, k => if 0 ≤ k then 1 else 0
  | n + 1, k => if k < 0 then 0 else (-1 : ℤ) ^ k.toNat * (n.choose k.toNat : ℤ)

lemma coeff_step (n : ℕ) (k : ℤ) : coeff (n + 1) k = coeff n k - coeff n (k - 1) := by
  rcases lt_or_ge k 0 with hk | hk
  · cases n <;> simp [coeff, hk, hk.not_ge, show k - 1 < 0 by omega, show k < 1 by omega]
  lift k to ℕ using hk
  rcases k with _ | j
  · cases n <;> simp [coeff]
  have h : (0 : ℤ) ≤ j + 1 := by omega
  cases n <;> simp [coeff, h, h.not_gt, (Int.natCast_nonneg j).not_gt, Nat.choose_succ_succ', pow_succ] <;> ring

noncomputable def total {n : ℕ} (σ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, p (σ (x i))

lemma sublevel {σ : ℝ → ℝ} (hs : σ = id ∨ σ = Neg.neg) (n : ℕ) (k : ℤ) :
    HasEulerIntegral n (fun x => flag (total σ x) (level n k)) (coeff n k) := by
  induction n generalizing k with
  | zero =>
    refine if_congr ?_ rfl rfl
    simp [total, level, mul_nonneg_iff_of_pos_right height_pos]
    norm_cast
    omega
  | succ n ih =>
    rw [coeff_step]
    refine ⟨_, fun y => ?_, (ih k).sub (ih (k - 1))⟩
    convert line_cubic hs (level (n + 1) k - total σ y) using 1
    · simp [flag, total, Fin.sum_univ_succ, le_sub_iff_add_le]
    · unfold flag level
      push_cast
      congr 1 <;> exact if_congr (by constructor <;> intro <;> linarith) rfl rfl

/- 用相反方向的两个次水平集作容斥。 -/
lemma cubic_integral (m : ℕ) : HasEulerChar (cubic (2 * m + 1))
    (1 + 2 * (-1 : ℤ) ^ m * ((2 * m).choose m : ℤ)) := by
  have h := (sublevel (σ := id) (Or.inl rfl) (2 * m + 1) m).sub
    ((integral_const (2 * m + 1) 1).sub (sublevel (σ := Neg.neg) (Or.inr rfl) (2 * m + 1) m))
  rw [show level (2 * m + 1) m = 0 by unfold level; push_cast; ring,
    (odd_two_mul_add_one m).neg_one_pow] at h
  unfold HasEulerChar
  convert h using 1
  · funext x
    simp only [Set.indicator, flag, show total Neg.neg x = -total id x by simp [total, p_neg], neg_nonpos,
      show x ∈ cubic (2 * m + 1) ↔ total id x ≤ 0 ∧ 0 ≤ total id x from le_antisymm_iff]
    split_ifs <;> simp_all <;> linarith
  · simp [coeff, (Int.natCast_nonneg m).not_gt]
    ring

/- 临界点处，每一项为 ±height，因此奇数项的和不可能为零。 -/
lemma regular (m : ℕ) (x : Fin (2 * m + 1) → ℝ) (hx : x ∈ cubic (2 * m + 1)) :
    ∃ i, 3 * x i ^ 2 - 1 ≠ 0 := by
  by_contra! h
  have : ∀ i, ∃ k : ℤ, p (x i) = (2 * k - 1) * height := fun i => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x i ^ 2 = crit ^ 2 by rw [crit_sq]; linarith [h i])
      with e | e
    exacts [⟨0, by simp [e, p_crit]⟩, ⟨1, by rw [e, p_neg, p_crit]; push_cast; ring⟩]
  choose k hk using this
  change ∑ i, p (x i) = 0 at hx
  simp only [hk, ← Finset.sum_mul, mul_eq_zero, height_pos.ne', or_false] at hx
  have : ∑ i, (2 * k i - 1) = 0 := by exact_mod_cast hx
  simp [← Finset.mul_sum] at this
  omega

lemma growth (m : ℕ) :
    (2 : ℤ) ^ m ≤ |1 + 2 * (-1 : ℤ) ^ m * ((2 * m).choose m : ℤ)| := by
  have hb : 2 ^ m ≤ (2 * m).choose m := by
    rw [← Nat.sum_range_choose_sq, ← Nat.sum_range_choose]
    exact Finset.sum_le_sum fun i _ => Nat.le_self_pow two_ne_zero _
  have : (0 : ℤ) < 2 ^ m := by positivity
  zify at hb
  rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h, le_abs] <;> omega

end OMA.S_mo_84076_c2

open OMA.S_mo_84076_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_84076_c2.main := by
  intro m
  have hm := cubic_integral m
  exact ⟨regular m, fun z => ⟨(HasEulerIntegral.unique · hm), (· ▸ hm)⟩,
    fun z hz => HasEulerIntegral.unique hz hm ▸ growth m⟩
