import OMAStatements.S_mo_379228_c2

noncomputable section

namespace DensityBoundary

open Filter Topology Finset OMA.S_mo_379228_c2

theorem scale_pos (k n : ℕ) : 0 < scale k n := by
  cases k <;> simp [scale]

theorem weight_pos (k n : ℕ) : 0 < weight k n := by
  induction k <;> simp [weight, *, scale_pos]

theorem mass_pos (k n : ℕ) (hn : 0 < n) : 0 < mass k n :=
  sum_pos (fun i _ => weight_pos k i) (nonempty_range_iff.2 hn.ne')

-- 尺度单调，且每阶权重控制同阶尺度的增量。
theorem increment (k n : ℕ) : scale k n ≤ scale k (n+1) ∧ scale k (n+1) - scale k n ≤ weight k n := by
  induction k with
  | zero =>
    exact ⟨max_le_max le_rfl (by simp), (max_sub_max_le_max _ _ _ _).trans (by simp [weight])⟩
  | succ k ih =>
    have h := scale_pos k n
    have h' := scale_pos k (n+1)
    refine ⟨max_le_max le_rfl (Real.log_le_log h ih.1),
      (max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using (weight_pos (k+1) n).le) ?_)⟩
    rw [← Real.log_div h'.ne' h.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos h' h)).trans ?_
    rw [div_sub_one h.ne']
    exact div_le_div_of_nonneg_right ih.2 h.le

-- 累加增量即得分母发散。
theorem mass_top (k : ℕ) : Tendsto (mass k) atTop atTop := by
  have t : Tendsto (scale k) atTop atTop := by
    induction k <;> refine tendsto_atTop_mono (fun _ => le_max_right _ _) ?_
    exacts [tendsto_natCast_atTop_atTop, Real.tendsto_log_atTop.comp ‹_›]
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-scale k 0) t)
  exact (sum_range_sub (scale k) n).symm.trans_le (sum_le_sum fun i _ => (increment k i).2)

def total (k : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, weight k i * f i

def avg (k : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  total k f n / mass k n

-- 分部求和。若部分和有统一上界，除以递增的尺度后仍有同一上界。
theorem transfer {f : ℕ → ℝ} {k : ℕ} {C : ℝ} (h : ∀ n, total k f n ≤ C)
    (n : ℕ) : total (k+1) f n ≤ C := by
  have aux (m : ℕ) : (C - total k f m) / scale k m ≤ C - total (k+1) f m := by
    induction m with
    | zero =>
      have : 1 ≤ scale k 0 := by cases k <;> simp [scale]
      have := h 0
      simp_all [total, div_le_self]
    | succ m ih =>
      refine (div_le_div_of_nonneg_left (sub_nonneg.2 (h _)) (scale_pos k m) (increment k m).1).trans ?_
      simp only [total, sum_range_succ, weight] at ih ⊢
      linear_combination ih
  linarith [aux n, div_nonneg (sub_nonneg.2 (h n)) (scale_pos k n).le]

theorem upper {k : ℕ} {f : ℕ → ℝ} {p a : ℝ} (h : Tendsto (avg k f) atTop (𝓝 p)) (ha : p < a) :
    ∀ᶠ n in atTop, avg (k+1) f n < a := by
  obtain ⟨b, hpb, hba⟩ := exists_between ha
  have e (k n) : total k (fun i => f i - b) n = total k f n - mass k n * b := by
    simp [total, mass, mul_sub, sum_mul]
  obtain ⟨C, hC⟩ := (isBoundedUnder_of_eventually_le (a := 0)
      (show ∀ᶠ n in atTop, total k (fun i => f i - b) n ≤ 0 by
    filter_upwards [h.eventually_lt_const hpb, eventually_gt_atTop 0] with n hn hn'
    have := (div_lt_iff₀ (mass_pos k n hn')).1 hn
    linarith [e k n])).bddAbove_range
  filter_upwards [(mass_top (k+1)).eventually_gt_atTop (C / (a - b)), eventually_gt_atTop 0]
    with n hn hn'
  rw [div_lt_iff₀ (sub_pos.2 hba)] at hn
  have u := transfer (fun n => hC ⟨n, rfl⟩) n
  exact (div_lt_iff₀ (mass_pos _ n hn')).2 (by linarith [e (k+1) n])

theorem next_level {k : ℕ} {f : ℕ → ℝ} {p : ℝ} (h : Tendsto (avg k f) atTop (𝓝 p)) :
    Tendsto (avg (k+1) f) atTop (𝓝 p) := by
  have e (k n) : avg k (-f) n = -avg k f n := by simp [avg, total, neg_div]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a => upper h⟩
  filter_upwards [upper (h.neg.congr fun n => (e k n).symm) (neg_lt_neg ha)] with n hn
  linarith [e (k+1) n]

def χ (A : Set ℕ) := A.indicator (weight 0)

theorem avg_eq (A : Set ℕ) (k : ℕ) : avg k (χ A) = freq A k := by
  funext n
  simp [avg, total, freq, χ, weight, ← Set.indicator_mul_right]

theorem higher {k : ℕ} {f : ℕ → ℝ} {p : ℝ} (h : Tendsto (avg k f) atTop (𝓝 p))
    (j : ℕ) (hj : k ≤ j) : Tendsto (avg j f) atTop (𝓝 p) :=
  Nat.le_induction h (fun _ _ => next_level) j hj

theorem extends_levels (A : Set ℕ) (k : ℕ) (p : ℝ)
    (h : Tendsto (freq A k) atTop (𝓝 p)) : Multi A p := by
  intro ε he
  filter_upwards [eventually_ge_atTop k] with j hj
  rw [← avg_eq] at h ⊢
  exact Metric.tendsto_nhds.1 (higher h j hj) ε he

theorem indicator_bounds (A : Set ℕ) (k n : ℕ) :
    A.indicator (weight k) n ∈ Set.Icc 0 (weight k n) := by
  by_cases h : n ∈ A <;> simp [h, (weight_pos k n).le]

-- 平移后指标之差在第 0 阶的部分和望远镜相消。
theorem shift_zero (A : Set ℕ) : Tendsto (avg 0 fun i => χ A (i+1) - χ A i) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_atTop_nhds_zero_nat
  simp [avg, total, mass, weight, sum_range_sub (χ A)]
  exact mul_le_of_le_one_left (by positivity)
    (Real.dist_le_of_mem_Icc_01 (indicator_bounds A 0 n) (indicator_bounds A 0 0))

-- 外层阶数趋于无穷，内层先令截断点趋于无穷。
def tower : Filter (ℕ × ℕ) := atTop.curry atTop

instance : tower.NeBot :=
  (frequently_true_iff_neBot _).1 <| (frequently_curry_iff _).2 <| by simp [atTop_neBot]

def obs (A : Set ℕ) (z : ℕ × ℕ) := freq A z.1 z.2

theorem multi_iff (A : Set ℕ) (p : ℝ) : Multi A p ↔ Tendsto (obs A) tower (𝓝 p) :=
  Iff.symm Metric.tendsto_nhds

-- 同一个超滤子同时决定所有事件的概率。
theorem extend_ultra (U : Ultrafilter (ℕ × ℕ)) (hu : ↑U ≤ tower) :
    ∃ μ, Compatible μ ∧ ∀ A, Tendsto (obs A) U (𝓝 (μ A)) := by
  have lims (A : Set ℕ) : ∃ p ∈ Set.Icc (0 : ℝ) 1, Tendsto (obs A) U (𝓝 p) :=
    isCompact_Icc.ultrafilter_le_nhds (U.map (obs A)) <| tendsto_principal.2 <| .of_forall fun z =>
      have h := indicator_bounds A z.1
      have m : 0 ≤ mass z.1 z.2 := sum_nonneg fun i _ => (weight_pos _ i).le
      ⟨div_nonneg (sum_nonneg fun i _ => (h i).1) m, div_le_one_of_le₀ (sum_le_sum fun i _ => (h i).2) m⟩
  choose μ hμ ht using lims
  have extend (A p) (h : Multi A p) : μ A = p :=
    tendsto_nhds_unique (ht A) (((multi_iff A p).1 h).mono_left hu)
  refine ⟨μ, ⟨?_, fun A => (hμ A).1,
    fun A B hd => tendsto_nhds_unique (ht _) (((ht A).add (ht B)).congr fun z => ?_), fun A => ?_,
    fun A k p h => extend A p (extends_levels A k p h), extend⟩, ht⟩
  · exact extend _ _ (extends_levels _ 0 1 (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono
      fun n hn => by simp [freq, mass, weight, hn.ne'])))
  · simp only [obs, freq, Set.indicator_union_of_disjoint hd, sum_add_distrib, add_div]
  · refine sub_eq_zero.1 (tendsto_nhds_unique ((ht _).sub (ht A)) (.mono_left ?_ hu))
    exact Tendsto.curry (f := fun k n => freq (Nat.succ ⁻¹' A) k n - freq A k n) <| .of_forall fun k =>
      (higher (shift_zero A) k k.zero_le).congr fun n => by
        rw [← avg_eq, ← avg_eq]; simp [avg, total, mul_sub, sub_div]; rfl

theorem canonical (A : Set ℕ) (p : ℝ) :
    Multi A p ↔ ∀ μ, Compatible μ → μ A = p := by
  refine ⟨fun h μ hμ => hμ.2.2.2.2.2 A p h, fun h => ?_⟩
  rw [multi_iff, tendsto_iff_ultrafilter]
  intro U hu
  obtain ⟨μ, hμ, ht⟩ := extend_ultra U hu
  exact h μ hμ ▸ ht A

theorem freq_compl (A : Set ℕ) (k y : ℕ) (h : 0 < mass k y) : freq Aᶜ k y = 1 - freq A k y := by
  rw [← div_self h.ne']
  simp [freq, mass, Set.indicator_compl, sub_div]

theorem low (A : Set ℕ) (k x y : ℕ) (hxy : x < y) (hg : 4 * mass k x < mass k y)
    (ha : ∀ i ∈ Ico x y, i ∉ A) : freq A k y < 1 / 4 := by
  refine (div_lt_iff₀ (mass_pos k y (by omega))).2 ?_
  rw [← sum_subset (range_mono hxy.le) fun i hi hi' => Set.indicator_of_notMem (ha i (by simp_all)) _]
  have : ∑ i ∈ range x, A.indicator (weight k) i ≤ mass k x :=
    sum_le_sum fun i _ => (indicator_bounds A k i).2
  linarith

end DensityBoundary

open DensityBoundary Filter Finset OMA.S_mo_379228_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_379228_c2.main := by
  obtain ⟨μ, hμ, -⟩ := extend_ultra (.of tower) (Ultrafilter.of_le _)
  -- 第 m 个区间使前 m+1 种权重各自的累积质量增至原来的四倍以上。
  have ex (m x : ℕ) : ∃ n, x < n ∧ ∀ k ≤ m, 4 * mass k x < mass k n :=
    ((eventually_gt_atTop x).and ((Set.finite_Iic m).eventually_all.2 fun k _ =>
      (mass_top k).eventually_gt_atTop _)).exists
  choose s hs using ex
  obtain ⟨b, h⟩ : ∃ b : ℕ → ℕ, ∀ m, b m < b (m+1) ∧ ∀ k ≤ m, 4 * mass k (b m) < mass k (b (m+1)) :=
    ⟨Nat.rec 0 s, fun m => hs m _⟩
  have hb := strictMono_nat_of_lt_succ fun m => (h m).1
  let A : Set ℕ := {i | ∃ j, b (2*j) ≤ i ∧ i < b (2*j+1)}
  have osc : ¬ Multi A (μ A) := fun hp => by
    obtain ⟨k, hk⟩ := (hp (1/4) (by norm_num)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 hk
    obtain ⟨m, hm⟩ : ∃ m, m = 2*(k+N) := ⟨_, rfl⟩
    have v (a : ℕ) (ha : N ≤ a) := abs_lt.1 (hN (b a) (ha.trans (hb.id_le a)))
    have v₁ := (v (m+1) (by omega)).2
    have v₂ := (v (m+2) (by omega)).1
    have u := low Aᶜ k _ (b (m+1)) (hb m.lt_succ_self) ((h m).2 k (by omega))
      fun i hi h => h ⟨k+N, by simpa [hm] using hi⟩
    rw [freq_compl A k _ (mass_pos _ _ ((b m).zero_le.trans_lt (hb m.lt_succ_self)))] at u
    have l := low A k _ (b (m+2)) (hb (m+1).lt_succ_self) ((h _).2 k (by omega))
      fun i hi ⟨j, hj⟩ => by
        rw [mem_Ico] at hi
        have := hb.lt_iff_lt.1 (hi.1.trans_lt hj.2)
        have := hb.lt_iff_lt.1 (hj.1.trans_lt hi.2)
        omega
    linarith
  obtain ⟨ν, hν, hne⟩ := not_forall₂.1 (mt (canonical A (μ A)).2 osc)
  exact ⟨extends_levels, ⟨μ, hμ⟩, canonical, A, μ, ν, hμ, hν, Ne.symm hne⟩
