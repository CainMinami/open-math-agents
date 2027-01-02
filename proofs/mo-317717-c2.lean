import OMAStatements.S_mo_317717_c2

namespace OMA.S_mo_317717_c2
open MeasureTheory Set Filter Topology
noncomputable section

variable {n : ℕ}

def val (x : Sample n) : Poly n →ₐ[ℚ] ℝ := MvPolynomial.aeval x

def err (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

/- 两种递推共用同一误差估计。若当前误差为 d，则下一步至少消去 d²/2。
   对平方根，这是因为 r² - z² ≥ (r - z)²。对最小值，这是因为
   (a - z)(b - z) ≥ (min a b - z)²。两者都从 0 开始且不会越过目标。 -/
lemma err_step (k : ℕ) {d : ℝ} (hd : d ≤ err k) :
    d - d^2 / 2 ≤ err (k+1) := by
  have he : err k ≤ 1 := by
    unfold err
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ err k - (err k)^2 / 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 2 - err k - d by linarith)]
    _ ≤ _ := by
      unfold err
      push_cast
      field_simp
      nlinarith

lemma err_nonneg (k : ℕ) : 0 ≤ err k := by unfold err; positivity

lemma root_bounds (x : Sample n) (s : Poly n) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : val x s = r^2) (k : ℕ) :
    let z := val x (rootPoly s k)
    0 ≤ z ∧ z ≤ r ∧ r - z ≤ err k ∧ z ≤ val x (rootPoly s (k+1)) := by
  have step (j : ℕ) : val x (rootPoly s (j+1)) =
      val x (rootPoly s j) + (r^2 - (val x (rootPoly s j))^2) / 2 := by
    rw [rootPoly, map_add, map_mul, map_sub, map_pow, hs]
    simp [val]
    ring
  have inc {z : ℝ} (hz : 0 ≤ z) (h : z ≤ r) : z ≤ z + (r^2 - z^2) / 2 := by
    nlinarith
  induction k with
  | zero =>
    rw [step, rootPoly, map_zero]
    exact ⟨le_rfl, hr.1, by norm_num [err]; exact hr.2, inc le_rfl hr.1⟩
  | succ k ih =>
    obtain ⟨h0, hu, he, hm⟩ := ih
    rw [step (k+1), step k]
    have hl := inc h0 hu
    have ht : val x (rootPoly s k) + (r^2 - val x (rootPoly s k)^2) / 2 ≤ r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ 2-r-val x (rootPoly s k) by linarith [hr.2])]
    exact ⟨h0.trans hl, ht, by nlinarith [err_step k he, mul_nonneg h0 (sub_nonneg.mpr hu)], inc (h0.trans hl) ht⟩

lemma min_bounds (x : Sample n) (a b : Poly n)
    (ha : val x a ∈ Icc (0 : ℝ) 1) (hb : val x b ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    let z := val x (minPoly a b k)
    0 ≤ z ∧ z ≤ min (val x a) (val x b) ∧ min (val x a) (val x b) - z ≤ err k := by
  induction k with
  | zero =>
    rw [minPoly, map_zero]
    exact ⟨le_rfl, le_min ha.1 hb.1, by norm_num [err]; exact Or.inl ha.2⟩
  | succ k ih =>
    obtain ⟨h0, hu, he⟩ := ih
    rw [minPoly]
    simp only [map_add, map_mul, map_sub]
    have ha' := hu.trans (min_le_left _ _)
    have hb' := hu.trans (min_le_right _ _)
    have h1 := sub_nonneg.mpr ha'
    have h2 := sub_nonneg.mpr hb'
    have hc : val x (MvPolynomial.C (1/2 : ℚ)) = 1/2 := by simp [val]
    rw [hc]
    have hp := mul_nonneg h1 h2
    refine ⟨add_nonneg h0 (mul_nonneg (by norm_num) hp), le_min ?_ ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show val x b - val x (minPoly a b k) ≤ 1
        by linarith [hb.2]) h1]
    · nlinarith [mul_le_mul_of_nonneg_right (show val x a - val x (minPoly a b k) ≤ 1
        by linarith [ha.2]) h2]
    · have hm := mul_le_mul (sub_le_sub (min_le_left (val x a) (val x b)) (le_refl (val x (minPoly a b k))))
          (sub_le_sub (min_le_right (val x a) (val x b)) (le_refl (val x (minPoly a b k)))) (sub_nonneg.mpr hu) h1
      nlinarith [err_step k he, sq_nonneg (min (val x a) (val x b) - val x (minPoly a b k))]

/- 随着 k 增加，两个输入多项式本身也在变大，因此还需比较不同输入的迭代。 -/
lemma step_mono {a b A B z Z : ℝ}
    (ha : a ≤ A) (hb : b ≤ B) (hA : A ≤ 1) (hB : B ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ min a b) (h : z ≤ Z) :
    z + 1/2 * ((a-z)*(b-z)) ≤ Z + 1/2 * ((A-Z)*(B-Z)) := by
  have h1 := mul_le_mul (sub_le_sub ha (le_refl z)) (sub_le_sub hb (le_refl z))
    (sub_nonneg.mpr (hz'.trans (min_le_right _ _)))
    (sub_nonneg.mpr ((hz'.trans (min_le_left _ _)).trans ha))
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-A-B+Z+z by linarith)]

lemma min_inc (x : Sample n) (a b A B : Poly n)
    (ha : val x a ∈ Icc (0 : ℝ) 1) (hb : val x b ∈ Icc (0 : ℝ) 1)
    (hA : val x A ∈ Icc (0 : ℝ) 1) (hB : val x B ∈ Icc (0 : ℝ) 1)
    (h : val x a ≤ val x A) (g : val x b ≤ val x B) (k : ℕ) :
    val x (minPoly a b k) ≤ val x (minPoly A B (k+1)) := by
  induction k with
  | zero =>
    rw [minPoly, map_zero]
    exact (min_bounds x A B hA hB 1).1
  | succ k ih =>
    rw [minPoly.eq_2 a b k, minPoly.eq_2 A B (k+1)]
    simp only [map_add, map_mul, map_sub]
    have hc : val x (MvPolynomial.C (1/2 : ℚ)) = 1/2 := by simp [val]
    rw [hc]
    exact step_mono h g hA.2 hB.2 (min_bounds x a b ha hb k).1
      (min_bounds x a b ha hb k).2.1 ih

lemma edge_bounds {x : Sample n} (hx : x ∈ cube n) (j i : Fin n) (k : ℕ) :
    let z := val x (rootPoly (edgeSq j i) k)
    let r := Real.sqrt (sqDist x j i) / 2
    0 ≤ z ∧ z ≤ r ∧ r - z ≤ err k ∧
      z ≤ val x (rootPoly (edgeSq j i) (k+1)) ∧ r ≤ 1 := by
  have bound (u v : I n) : (x u - x v)^2 ≤ 1 := by
    have hu : x u ∈ Icc (0 : ℝ) 1 := hx u (mem_univ _)
    have hv : x v ∈ Icc (0 : ℝ) 1 := hx v (mem_univ _)
    nlinarith [hu.1, hu.2, hv.1, hv.2]
  have hs : 0 ≤ sqDist x j i := by unfold sqDist; positivity
  have hr : Real.sqrt (sqDist x j i) / 2 ≤ 1 := by
    have ht : sqDist x j i ≤ 2 := by
      unfold sqDist
      exact (add_le_add (bound _ _) (bound _ _)).trans (by norm_num)
    nlinarith [Real.sq_sqrt hs]
  have he : val x (edgeSq j i) = (Real.sqrt (sqDist x j i) / 2)^2 := by
    rw [div_pow, Real.sq_sqrt hs]
    simp [val, edgeSq, sqDist]
    ring
  obtain ⟨h1,h2,h3,h4⟩ := root_bounds x _ _ ⟨by positivity, hr⟩ he k
  exact ⟨h1,h2,h3,h4,hr⟩

lemma mean_bounds (hn : 0 < n) {x : Sample n} (hx : x ∈ cube n) (p : Match n) (k : ℕ) :
    let z := val x (meanPoly k p)
    z ∈ Icc (0 : ℝ) 1 ∧ 2 * n * z ≤ cost x p ∧ cost x p ≤ 2 * n * (z + err k) ∧
      z ≤ val x (meanPoly (k+1) p) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let f (m : ℕ) (i : Fin n) := val x (rootPoly (edgeSq (p i) i) m)
  have hv (m : ℕ) : val x (meanPoly m p) = (∑ i, f m i) / (n : ℝ) := by
    simp [meanPoly, f, val, div_eq_inv_mul]
  have H (i : Fin n) := edge_bounds hx (p i) i k
  have h0 : 0 ≤ ∑ i, f k i := Finset.sum_nonneg fun i _ => (H i).1
  have h1 : ∑ i, f k i ≤ ∑ _i : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => (H i).2.1.trans (H i).2.2.2.2
  have h2 : ∑ i, f k i ≤ ∑ i, Real.sqrt (sqDist x (p i) i) / 2 :=
    Finset.sum_le_sum fun i _ => (H i).2.1
  have h3 : ∑ i, (Real.sqrt (sqDist x (p i) i) / 2 - f k i) ≤ ∑ _i : Fin n, err k :=
    Finset.sum_le_sum fun i _ => (H i).2.2.1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_sub_distrib, ← Finset.sum_div] at h1 h2 h3
  rw [hv, hv]
  refine ⟨⟨div_nonneg h0 hn'.le, (div_le_iff₀ hn').mpr (by simpa using h1)⟩, ?_, ?_, ?_⟩
  · unfold cost
    rw [mul_assoc, mul_div_cancel₀ _ hn'.ne']
    linarith
  · unfold cost
    rw [mul_assoc, mul_add (n : ℝ), mul_div_cancel₀ _ hn'.ne']
    linarith
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (H i).2.2.2.1) hn'.le

/- 除以 2n 后，任一匹配的费用都在 [0,1] 中。对排列列表归纳，
   每做一次二元比较最多再损失 err k。列表含全部排列时即可夹住全局最优值。 -/
lemma all_bounds (hn : 0 < n) {x : Sample n} (hx : x ∈ cube n)
    (ps : List (Match n)) (k : ℕ) :
    let z := val x (tournament k ps)
    z ∈ Icc (0 : ℝ) 1 ∧
    (∀ p ∈ ps, 2 * n * z ≤ cost x p) ∧
    best x ≤ 2 * n * (z + ((ps.length : ℝ) + 1) * err k) ∧
    z ≤ val x (tournament (k+1) ps) := by
  have hn' : 0 ≤ 2 * (n : ℝ) := by positivity
  have opt (p : Match n) : best x ≤ cost x p :=
    Finset.inf'_le (cost x) (Finset.mem_univ p)
  induction ps generalizing k with
  | nil =>
    simp only [tournament, map_one, List.length_nil, Nat.cast_zero, zero_add, one_mul]
    refine ⟨⟨zero_le_one, le_rfl⟩, by simp, ?_, le_rfl⟩
    have H := mean_bounds hn hx (1 : Match n) k
    exact ((opt 1).trans H.2.2.1).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left H.1.2 _) hn')
  | cons p ps ih =>
    have H := mean_bounds hn hx p k
    have G := ih k
    have M := min_bounds x _ _ H.1 G.1 k
    simp only [tournament, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨⟨M.1, (M.2.1.trans (min_le_left _ _)).trans H.1.2⟩, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (mul_le_mul_of_nonneg_left (M.2.1.trans (min_le_left _ _)) hn').trans H.2.1
      · exact (mul_le_mul_of_nonneg_left (M.2.1.trans (min_le_right _ _)) hn').trans (G.2.1 q hq)
    · have he := M.2.2
      rcases le_total (val x (meanPoly k p)) (val x (tournament k ps)) with h|h
      · rw [min_eq_left h] at he
        refine ((opt p).trans H.2.2.1).trans (mul_le_mul_of_nonneg_left ?_ hn')
        nlinarith [err_nonneg k, Nat.cast_nonneg (α := ℝ) ps.length]
      · rw [min_eq_right h] at he
        refine G.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ hn')
        linarith
    · exact min_inc x _ _ _ _ H.1 G.1 (mean_bounds hn hx p (k+1)).1 (ih (k+1)).1
        H.2.2.2 G.2.2.2 k

lemma cube_compact (n : ℕ) : IsCompact (cube n) := isCompact_univ_pi fun _ => isCompact_Icc

/- 独立性使联合矩分解成一维矩。每个坐标的 d 次矩为 1/(d+1)，
   所以展开后的有限和可以完全在有理数域内计算。 -/
lemma monomial_integral (d : I n →₀ ℕ) :
    (∫ x in cube n, ∏ i : I n, x i ^ d i) = ∏ i : I n, ((d i : ℝ) + 1)⁻¹ := by
  unfold cube
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (E := fun _ : I n => ℝ) (fun i y => y ^ d i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

lemma expansion (P : Poly n) (x : Sample n) :
    val x P = ∑ d ∈ P.support, ((P.coeff d : ℚ) : ℝ) * ∏ i : I n, x i ^ d i := by
  rw [val, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  have he := Finsupp.prod_fintype d (fun i k => x i ^ k) (by simp)
  simp only [Finsupp.prod] at he
  rw [he]
  rfl

lemma poly_integral (P : Poly n) :
    (∫ x in cube n, val x P) = (moment P : ℝ) := by
  simp_rw [expansion]
  rw [integral_finsetSum]
  · unfold moment
    push_cast
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, monomial_integral]
  · intro d _
    apply ContinuousOn.integrableOn_compact (cube_compact n)
    apply Continuous.continuousOn
    fun_prop

def estimate (k : ℕ) (x : Sample n) : ℝ := 2 * n * val x (tournament k (perms n))

lemma estimate_integral (n k : ℕ) :
    (∫ x in cube n, estimate k x) = (partialMean n k : ℝ) := by
  unfold estimate partialMean
  rw [integral_const_mul, poly_integral]
  push_cast
  rfl

lemma estimate_int (n k : ℕ) : IntegrableOn (estimate k) (cube n) := by
  apply ContinuousOn.integrableOn_compact (cube_compact n)
  apply Continuous.continuousOn
  unfold estimate
  simp_rw [expansion]
  fun_prop

lemma best_int (n : ℕ) : IntegrableOn best (cube n) := by
  apply ContinuousOn.integrableOn_compact (cube_compact n)
  apply Continuous.continuousOn
  have h := Continuous.finset_inf' (s := Finset.univ) (f := fun p : Match n => fun x => cost x p)
    Finset.univ_nonempty (by intro p _; unfold cost sqDist; fun_prop)
  have he : (best : Sample n → ℝ) =
      Finset.univ.inf' Finset.univ_nonempty (fun p : Match n => fun x => cost x p) := by
    funext x
    rw [Finset.inf'_apply]
    rfl
  rw [he]
  exact h

lemma perms_mem (p : Match n) : p ∈ perms n := by
  let _ := permOrder n
  exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ p)

lemma perms_length (n : ℕ) : (perms n).length = Nat.factorial n := by
  let _ := permOrder n
  unfold perms
  rw [Finset.length_sort, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

lemma init (n : ℕ) : partialMean n 0 = 0 := by
  have hn : perms n ≠ [] := List.ne_nil_of_mem (perms_mem (1 : Match n))
  unfold partialMean
  cases h : perms n with
  | nil => exact False.elim (hn h)
  | cons p ps => simp [tournament, minPoly, moment]

lemma lower (hn : 0 < n) (k : ℕ) :
    (partialMean n k : ℝ) ≤ ∫ x in cube n, best x := by
  rw [← estimate_integral]
  apply setIntegral_mono_on (estimate_int n k) (best_int n) (cube_compact n).measurableSet
  intro x hx
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cost x)
  unfold best
  rw [hp]
  exact (all_bounds hn hx (perms n) k).2.1 p (perms_mem p)

lemma increasing (hn : 0 < n) (k : ℕ) : 0 ≤ term n k := by
  apply sub_nonneg.mpr
  suffices (partialMean n k : ℝ) ≤ (partialMean n (k+1) : ℝ) by exact_mod_cast this
  rw [← estimate_integral, ← estimate_integral]
  apply setIntegral_mono_on (estimate_int n k) (estimate_int n (k+1)) (cube_compact n).measurableSet
  intro x hx
  exact mul_le_mul_of_nonneg_left (all_bounds hn hx (perms n) k).2.2.2 (by positivity)

lemma upper (hn : 0 < n) (k : ℕ) :
    (∫ x in cube n, best x) - (partialMean n k : ℝ) ≤
      4 * n * ((Nat.factorial n : ℝ) + 1) / ((k : ℝ) + 2) := by
  let C := 4 * n * ((Nat.factorial n : ℝ) + 1) / ((k : ℝ) + 2)
  have hc : IntegrableOn (fun _ : Sample n => C) (cube n) :=
    continuous_const.continuousOn.integrableOn_compact (cube_compact n)
  have hi : (∫ _x in cube n, C) = C := by
    rw [setIntegral_const]
    rw [Measure.real, cube, volume_pi_pi]
    simp [Real.volume_Icc]
  rw [← estimate_integral, ← integral_sub (best_int n) (estimate_int n k)]
  calc
    _ ≤ (∫ _x in cube n, C) := by
      apply setIntegral_mono_on ((best_int n).sub (estimate_int n k)) hc (cube_compact n).measurableSet
      intro x hx
      have h := (all_bounds hn hx (perms n) k).2.2.1
      rw [perms_length] at h
      rw [Pi.sub_apply]
      unfold estimate C
      unfold err at h
      apply sub_le_iff_le_add.mpr
      exact h.trans (le_of_eq (by ring))
    _ = _ := hi

end
end OMA.S_mo_317717_c2

open OMA.S_mo_317717_c2 Filter Topology MeasureTheory

/- 相邻两次期望的差非负，前 m 项相加恰好得到 partialMean n m。 -/
theorem OMA.solution : type_of% @OMA.S_mo_317717_c2.main := by
  intro n hn
  refine ⟨?_, increasing hn, upper hn⟩
  have h0 (k : ℕ) : (0 : ℝ) ≤ term n k := by exact_mod_cast increasing hn k
  rw [hasSum_iff_tendsto_nat_of_nonneg h0]
  have ht (m : ℕ) : ∑ k ∈ Finset.range m, (term n k : ℝ) = (partialMean n m : ℝ) := by
    unfold term
    push_cast
    rw [Finset.sum_range_sub (fun k => (partialMean n k : ℝ)), init]
    simp
  simp_rw [ht]
  have hv : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun k : ℕ => 4 * n * ((Nat.factorial n : ℝ) + 1) / ((k : ℝ) + 2))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hv
  have hl := (tendsto_const_nhds (x := ∫ x in cube n, best x)).sub hz
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => by dsimp; linarith [upper hn k]) (lower hn)
