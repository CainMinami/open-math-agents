import OMAStatements.S_mo_379228_c2

open Filter Topology Finset
open OMA.S_mo_379228_c2

namespace DensityBoundary

private theorem scale_one (k n : ℕ) : 1 ≤ scale k n := by
  cases k <;> simp [scale]

private theorem scale_pos (k n : ℕ) : 0 < scale k n :=
  zero_lt_one.trans_le (scale_one k n)

private theorem weight_pos (k n : ℕ) : 0 < weight k n := by
  induction k with
  | zero => simp [weight]
  | succ k ih => exact div_pos ih (scale_pos k n)

private theorem mass_pos (k n : ℕ) (hn : 0 < n) : 0 < mass k n :=
  sum_pos (fun i _ => weight_pos k i) (nonempty_range_iff.mpr hn.ne')

private theorem scale_mono (k : ℕ) : Monotone (scale k) := by
  induction k with
  | zero =>
    intro i j h
    exact max_le_max le_rfl (Nat.cast_le.mpr h)
  | succ k ih =>
    intro i j h
    exact max_le_max le_rfl (Real.log_le_log (scale_pos k i) (ih h))

private theorem scale_top (k : ℕ) : Tendsto (scale k) atTop atTop := by
  induction k with
  | zero => exact tendsto_atTop_mono (fun n => le_max_right 1 (n : ℝ)) tendsto_natCast_atTop_atTop
  | succ k ih =>
    exact tendsto_atTop_mono (fun n => le_max_right 1 (Real.log (scale k n)))
      (Real.tendsto_log_atTop.comp ih)

-- 每阶权重控制同阶尺度的增量，累加即得分母发散。
private theorem increment (k n : ℕ) : scale k (n+1) - scale k n ≤ weight k n := by
  induction k with
  | zero =>
    simp only [scale, weight, Nat.cast_add, Nat.cast_one]
    have h := le_max_right (1 : ℝ) (n : ℝ)
    have g := le_max_left (1 : ℝ) (n : ℝ)
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  | succ k ih =>
    have h := scale_pos k n
    have u := Real.log_le_sub_one_of_pos (div_pos (scale_pos k (n+1)) h)
    rw [Real.log_div (scale_pos k (n+1)).ne' h.ne'] at u
    rw [scale, scale, weight, sub_le_iff_le_add]
    apply max_le
    · exact le_add_of_nonneg_of_le (div_pos (weight_pos k n) h).le (le_max_left _ _)
    · have v := div_le_div_of_nonneg_right ih h.le
      rw [sub_div, div_self h.ne'] at v
      linarith [le_max_right (1 : ℝ) (Real.log (scale k n))]

private theorem mass_top (k : ℕ) : Tendsto (mass k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(scale_top k).eventually (eventually_ge_atTop (b + scale k 0))] with n hn
  refine (le_sub_iff_add_le.mpr hn).trans ?_
  rw [← sum_range_sub (scale k) n]
  exact sum_le_sum fun i _ => increment k i

private noncomputable def total (k : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, weight k i * f i

private noncomputable def avg (k : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  total k f n / mass k n

-- 分部求和。若部分和有统一上界，除以递增的尺度后仍有同一上界。
private theorem transfer {f : ℕ → ℝ} {k : ℕ} {C : ℝ} (h : ∀ n, total k f n ≤ C)
    (n : ℕ) : total (k+1) f n ≤ C := by
  have aux (m : ℕ) :
      (C - total k f m) / scale k m ≤ C - total (k+1) f m := by
    induction m with
    | zero =>
      have hc := h 0
      simp [total] at hc
      simpa [total] using div_le_self hc (scale_one k 0)
    | succ m ih =>
      refine (div_le_div_of_nonneg_left (sub_nonneg.mpr (h (m+1)))
        (scale_pos k m) (scale_mono k (Nat.le_succ m))).trans ?_
      simp only [total, sum_range_succ, weight] at ih ⊢
      rw [← sub_sub, sub_div]
      rw [← sub_sub, div_mul_eq_mul_div]
      exact sub_le_sub ih le_rfl
  exact sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr (h n)) (scale_pos k n).le).trans (aux n))

private theorem cap {f : ℕ → ℝ} {k : ℕ} (h : ∀ᶠ n in atTop, total k f n ≤ 0) :
    ∃ C : ℝ, ∀ n, total k f n ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨C, hC⟩ := ((Set.finite_Iic N).image (total k f)).bddAbove
  refine ⟨max 0 C, fun n => ?_⟩
  rcases le_total N n with hn | hn
  · exact (hN n hn).trans (le_max_left _ _)
  · exact (hC ⟨n, hn, rfl⟩).trans (le_max_right _ _)

private theorem total_sub (k : ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    total k (fun i => f i - g i) n = total k f n - total k g n := by
  simp [total, mul_sub, sum_sub_distrib]

private theorem total_const (k : ℕ) (c : ℝ) (n : ℕ) :
    total k (fun _ => c) n = mass k n * c := by
  simp [total, mass, sum_mul]

private theorem next_level {k : ℕ} {f : ℕ → ℝ} {p : ℝ}
    (h : Tendsto (avg k f) atTop (𝓝 p)) : Tendsto (avg (k+1) f) atTop (𝓝 p) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b, hab, hbp⟩ := exists_between ha
    have hb : ∀ᶠ n in atTop, total k (fun i => b - f i) n ≤ 0 := by
      filter_upwards [h.eventually (lt_mem_nhds hbp), eventually_gt_atTop 0] with n hn hn'
      rw [total_sub, total_const, sub_nonpos, mul_comm]
      exact ((lt_div_iff₀ (mass_pos k n hn')).mp hn).le
    obtain ⟨C, hC⟩ := cap hb
    have hc : Tendsto (fun n => C / mass (k+1) n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (mass_top _)
    filter_upwards [hc.eventually (gt_mem_nhds (sub_pos.mpr hab)), eventually_gt_atTop 0]
      with n hn hn'
    have u := transfer hC n
    rw [total_sub, total_const] at u
    have v := (div_lt_iff₀ (mass_pos (k+1) n hn')).mp hn
    exact (lt_div_iff₀ (mass_pos (k+1) n hn')).mpr (by linarith)
  · intro a ha
    obtain ⟨b, hpb, hba⟩ := exists_between ha
    have hb : ∀ᶠ n in atTop, total k (fun i => f i - b) n ≤ 0 := by
      filter_upwards [h.eventually (gt_mem_nhds hpb), eventually_gt_atTop 0] with n hn hn'
      rw [total_sub, total_const, sub_nonpos, mul_comm]
      exact ((div_lt_iff₀ (mass_pos k n hn')).mp hn).le
    obtain ⟨C, hC⟩ := cap hb
    have hc : Tendsto (fun n => C / mass (k+1) n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (mass_top _)
    filter_upwards [hc.eventually (gt_mem_nhds (sub_pos.mpr hba)), eventually_gt_atTop 0]
      with n hn hn'
    have u := transfer hC n
    rw [total_sub, total_const] at u
    have v := (div_lt_iff₀ (mass_pos (k+1) n hn')).mp hn
    exact (div_lt_iff₀ (mass_pos (k+1) n hn')).mpr (by linarith)
private noncomputable def χ (A : Set ℕ) : ℕ → ℝ := A.indicator (fun _ => 1)

private theorem avg_eq (A : Set ℕ) (k : ℕ) : avg k (χ A) = freq A k := by
  funext n
  simp only [avg, total, freq, χ]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [hi]

private theorem higher {k : ℕ} {f : ℕ → ℝ} {p : ℝ} (h : Tendsto (avg k f) atTop (𝓝 p))
    (j : ℕ) (hj : k ≤ j) : Tendsto (avg j f) atTop (𝓝 p) := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hj ih => exact next_level ih

private theorem extends_levels (A : Set ℕ) (k : ℕ) (p : ℝ)
    (h : Tendsto (freq A k) atTop (𝓝 p)) : Multi A p := by
  rw [← avg_eq] at h
  intro ε he
  filter_upwards [eventually_ge_atTop k] with j hj
  simpa only [avg_eq, Real.dist_eq] using Metric.tendsto_nhds.mp (higher h j hj) ε he

private theorem indicator_bounds (A : Set ℕ) (k n : ℕ) :
    A.indicator (weight k) n ∈ Set.Icc 0 (weight k n) := by
  by_cases h : n ∈ A <;> simp [h, (weight_pos k n).le]

private theorem freq_bounds (A : Set ℕ) (k n : ℕ) : freq A k n ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hn : n = 0
  · simp [freq, hn]
  have hp := mass_pos k n (Nat.pos_of_ne_zero hn)
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (indicator_bounds A k i).1) hp.le
  · exact (div_le_one hp).mpr (sum_le_sum fun i _ => (indicator_bounds A k i).2)

-- 平移后指标之差在第 0 阶的部分和望远镜相消。
private theorem shift_zero (A : Set ℕ) :
    Tendsto (avg 0 (fun i => χ (Nat.succ ⁻¹' A) i - χ A i)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 1 / mass 0 n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (mass_top _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n hn hn'
  have eu (i : ℕ) : χ (Nat.succ ⁻¹' A) i = χ A (i+1) := by
    by_cases h : i ∈ Nat.succ ⁻¹' A
    · simp only [χ, Set.indicator_of_mem h, Set.indicator_of_mem (show i+1 ∈ A from h)]
    · simp only [χ, Set.indicator_of_notMem h, Set.indicator_of_notMem (show i+1 ∉ A from h)]
  have e (i : ℕ) : χ A i ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : i ∈ A <;> simp [χ, h]
  have hb : |χ A n - χ A 0| ≤ 1 := abs_le.mpr
    ⟨by linarith [(e n).1, (e 0).2], by linarith [(e n).2, (e 0).1]⟩
  simp only [Real.dist_eq, sub_zero, avg, total, weight, one_mul, eu, sum_range_sub,
    abs_div, abs_of_pos (mass_pos 0 n hn')]
  exact (div_le_div_of_nonneg_right hb (mass_pos 0 n hn').le).trans_lt hn

-- 外层阶数趋于无穷，内层先令截断点趋于无穷。
private def tower : Filter (ℕ × ℕ) :=
  (atTop : Filter ℕ).bind fun k => (atTop : Filter ℕ).map (fun n => (k,n))

private theorem ev_tower {P : ℕ × ℕ → Prop} :
    (∀ᶠ z in tower, P z) ↔ ∀ᶠ k in atTop, ∀ᶠ n in atTop, P (k,n) := by
  simp only [tower, eventually_bind, eventually_map]

private theorem tower_ne : tower.NeBot := by
  refine ⟨fun h => ?_⟩
  have he := ev_tower.mp (eventually_false_iff_eq_bot.mpr h)
  obtain ⟨k, hk⟩ := he.exists
  exact hk.exists.choose_spec

private noncomputable def obs (A : Set ℕ) (z : ℕ × ℕ) := freq A z.1 z.2

private theorem multi_iff (A : Set ℕ) (p : ℝ) :
    Multi A p ↔ Tendsto (obs A) tower (𝓝 p) := by
  simp only [Multi, Metric.tendsto_nhds, ev_tower, obs, Real.dist_eq]

private theorem shift_diff (A : Set ℕ) :
    Tendsto (fun z => obs (Nat.succ ⁻¹' A) z - obs A z) tower (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  apply ev_tower.mpr
  refine Eventually.of_forall fun k => ?_
  have hv := Metric.tendsto_nhds.mp (higher (shift_zero A) k (Nat.zero_le _)) ε he
  have eq (n : ℕ) : avg k (fun i => χ (Nat.succ ⁻¹' A) i - χ A i) n =
      freq (Nat.succ ⁻¹' A) k n - freq A k n := by
    rw [← avg_eq, ← avg_eq]
    simp only [avg, total_sub, sub_div]
  simpa only [eq, obs] using hv

-- 同一个超滤子同时决定所有事件的概率。
private theorem extend_ultra (U : Ultrafilter (ℕ × ℕ)) (hu : ↑U ≤ tower) :
    ∃ μ, Compatible μ ∧ ∀ A, Tendsto (obs A) (↑U) (𝓝 (μ A)) := by
  have lims (A : Set ℕ) : ∃ p ∈ Set.Icc (0 : ℝ) 1, Tendsto (obs A) (↑U) (𝓝 p) := by
    have hm : ↑(U.map (obs A)) ≤ 𝓟 (Set.Icc (0 : ℝ) 1) := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      change ∀ᶠ z in (↑U : Filter (ℕ × ℕ)), obs A z ∈ Set.Icc (0 : ℝ) 1
      exact Eventually.of_forall fun z => freq_bounds A z.1 z.2
    obtain ⟨p, hp, h⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
    rw [Ultrafilter.coe_map] at h
    exact ⟨p, hp, h⟩
  choose μ hμ ht using lims
  have extend (A : Set ℕ) (p : ℝ) (h : Multi A p) : μ A = p :=
    tendsto_nhds_unique (ht A) (((multi_iff A p).mp h).mono_left hu)
  refine ⟨μ, ⟨?_, fun A => (hμ A).1, ?_, ?_, ?_, extend⟩, ht⟩
  · apply extend
    intro ε he
    refine Eventually.of_forall fun k => ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e : freq Set.univ k n = 1 := by
      simpa [freq, mass] using div_self (mass_pos k n hn).ne'
    simpa [e] using he
  · intro A B hd
    have eq : obs (A ∪ B) = fun z => obs A z + obs B z := by
      funext z
      simp only [obs, freq, Set.indicator_union_of_disjoint hd, sum_add_distrib, add_div]
    have h := ht (A ∪ B)
    rw [eq] at h
    exact tendsto_nhds_unique h ((ht A).add (ht B))
  · intro A
    exact sub_eq_zero.mp (tendsto_nhds_unique ((ht (Nat.succ ⁻¹' A)).sub (ht A))
      ((shift_diff A).mono_left hu))
  · exact fun A k p h => extend A p (extends_levels A k p h)

private theorem canonical (A : Set ℕ) (p : ℝ) :
    Multi A p ↔ ∀ μ, Compatible μ → μ A = p := by
  refine ⟨fun h μ hμ => hμ.2.2.2.2.2 A p h, fun h => ?_⟩
  rw [multi_iff, tendsto_iff_ultrafilter]
  intro U hu
  obtain ⟨μ, hμ, ht⟩ := extend_ultra U hu
  rw [← h μ hμ]
  exact ht A

-- 第 m 个区间使前 m+1 种权重各自的累积质量增至原来的四倍以上。
private theorem blocks :
    ∃ b : ℕ → ℕ, StrictMono b ∧
      ∀ m k : ℕ, k ≤ m → 4 * mass k (b m) < mass k (b (m+1)) := by
  have ev (m x : ℕ) : ∀ᶠ n in atTop, ∀ k ≤ m, 4 * mass k x < mass k n := by
    induction m with
    | zero =>
      filter_upwards [(mass_top 0).eventually (eventually_gt_atTop (4 * mass 0 x))]
        with n hn k hk
      have hk' : k = 0 := by omega
      exact hk'.symm ▸ hn
    | succ m ih =>
      filter_upwards [ih, (mass_top (m+1)).eventually (eventually_gt_atTop (4 * mass (m+1) x))]
        with n hold hnew k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact hnew
      · exact hold k (by omega)
  have ex (m x : ℕ) : ∃ n, x < n ∧ ∀ k ≤ m, 4 * mass k x < mass k n :=
    ((eventually_gt_atTop x).and (ev m x)).exists
  choose step hs using ex
  let b : ℕ → ℕ := Nat.rec 0 step
  exact ⟨b, strictMono_nat_of_lt_succ (fun m => (hs m (b m)).1),
    fun m => (hs m (b m)).2⟩

private theorem high (A : Set ℕ) (k x y : ℕ) (hxy : x < y)
    (hg : 4 * mass k x < mass k y) (ha : ∀ i, x ≤ i → i < y → i ∈ A) :
    3 / 4 < freq A k y := by
  have e : (∑ i ∈ range y, A.indicator (weight k) i) -
      (∑ i ∈ range x, A.indicator (weight k) i) = mass k y - mass k x := by
    unfold mass
    rw [sum_range_sub_sum_range hxy.le, sum_range_sub_sum_range hxy.le]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi', hi''⟩ := mem_filter.mp hi
    exact Set.indicator_of_mem (ha i hi'' (mem_range.mp hi')) _
  have hx : 0 ≤ ∑ i ∈ range x, A.indicator (weight k) i :=
    sum_nonneg fun i _ => (indicator_bounds A k i).1
  exact (lt_div_iff₀ (mass_pos k y (by omega))).mpr (by linarith)

private theorem low (A : Set ℕ) (k x y : ℕ) (hxy : x < y)
    (hg : 4 * mass k x < mass k y) (ha : ∀ i, x ≤ i → i < y → i ∉ A) :
    freq A k y < 1 / 4 := by
  have e : (∑ i ∈ range y, A.indicator (weight k) i) -
      (∑ i ∈ range x, A.indicator (weight k) i) = 0 := by
    rw [sum_range_sub_sum_range hxy.le]
    apply sum_eq_zero
    intro i hi
    obtain ⟨hi', hi''⟩ := mem_filter.mp hi
    exact Set.indicator_of_notMem (ha i hi'' (mem_range.mp hi')) _
  have hx : (∑ i ∈ range x, A.indicator (weight k) i) ≤ mass k x :=
    sum_le_sum fun i _ => (indicator_bounds A k i).2
  exact (div_lt_iff₀ (mass_pos k y (by omega))).mpr (by linarith)

private theorem oscillation : ∃ A, ∀ p, ¬ Multi A p := by
  obtain ⟨b, hb, hg⟩ := blocks
  let A : Set ℕ := {i | ∃ j : ℕ, b (2*j) ≤ i ∧ i < b (2*j+1)}
  refine ⟨A, fun p hp => ?_⟩
  obtain ⟨k, hk⟩ := (hp (1/4) (by norm_num)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp hk
  let m := 2 * (k+N)
  have hu : 3 / 4 < freq A k (b (m+1)) := by
    apply high A k (b m) _ (hb (Nat.lt_succ_self _)) (hg m k (by dsimp [m]; omega))
    exact fun i h₁ h₂ => ⟨k+N, h₁, h₂⟩
  have hl : freq A k (b (m+1+1)) < 1 / 4 := by
    apply low A k (b (m+1)) _ (hb (Nat.lt_succ_self _)) (hg (m+1) k (by dsimp [m]; omega))
    rintro i h₁ h₂ ⟨j, hj, hj'⟩
    have u := hb.lt_iff_lt.mp (lt_of_le_of_lt h₁ hj')
    have l := hb.lt_iff_lt.mp (lt_of_le_of_lt hj h₂)
    dsimp [m] at u l
    omega
  have v (a : ℕ) (ha : N ≤ a) := abs_lt.mp (hN (b a) (ha.trans (hb.id_le a)))
  have v₁ := (v (m+1) (by dsimp [m]; omega)).2
  have v₂ := (v (m+1+1) (by dsimp [m]; omega)).1
  linarith

private theorem result :
    (∃ μ, Compatible μ) ∧ (∃ A μ ν, Compatible μ ∧ Compatible ν ∧ μ A ≠ ν A) := by
  let : tower.NeBot := tower_ne
  obtain ⟨μ, hμ, _⟩ := extend_ultra (Ultrafilter.of tower) (Ultrafilter.of_le tower)
  obtain ⟨A, hA⟩ := oscillation
  have bad := mt (canonical A (μ A)).mpr (hA (μ A))
  push Not at bad
  obtain ⟨ν, hν, hne⟩ := bad
  exact ⟨⟨μ, hμ⟩, A, μ, ν, hμ, hν, Ne.symm hne⟩

end DensityBoundary

open DensityBoundary

theorem OMA.solution : type_of% @OMA.S_mo_379228_c2.main := by
  exact ⟨extends_levels, result.1, canonical, result.2⟩
