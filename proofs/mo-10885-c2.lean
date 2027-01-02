import OMAStatements.S_mo_10885_c2

open MeasureTheory Set Matrix OMA.S_mo_10885_c2
noncomputable section
namespace MetricIntegration

/- 先把正交象限的积分化为一维指数积分的乘积。对一般可逆矩阵，
换元只改变区域、权重行向量和整体的行列式因子。 -/

variable {m : ℕ} {t : ℝ}
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def orth (m : ℕ) : Set (Vec m) := univ.pi fun _ ↦ Ici 0

lemma mem_orth (x : Vec m) : x ∈ orth m ↔ ∀ i, 0 ≤ x i := by
  simp [orth, Pi.le_def]

def lap (t : ℝ) (w : Vec m) (s : Set (Vec m)) : ℝ :=
  ∫ x in s, Real.exp (-t * (w ⬝ᵥ x))

lemma orth_eval (ht : 0 < t) (w : Vec m) (hw : ∀ i, 0 < w i) :
    lap t w (orth m) = (∏ i, (w i)⁻¹) / t ^ m := by
  let f := fun i (u : ℝ) ↦ Real.exp ((-t * w i) * u)
  have hf (x : Vec m) : Real.exp (-t * (w ⬝ᵥ x)) = ∏ i, f i (x i) := by
    simp only [dotProduct, Finset.mul_sum, Real.exp_sum, f, mul_assoc]
  unfold lap
  simp_rw [hf]
  change (∫ x, ∏ i, f i (x i) ∂(Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ))).restrict
    (univ.pi (fun _ ↦ Ici 0))) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (E := fun _ : Fin m ↦ ℝ) f]
  have h (i : Fin m) : (∫ u in Ici 0, f i u) = (w i)⁻¹ / t := by
    unfold f
    rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr ht) (hw i))]
    simp [div_eq_mul_inv, mul_comm]
  simp_rw [h]
  simp [Finset.prod_div_distrib]

lemma lap_int (ht : 0 < t) {w : Vec m} (hw : ∀ i, 0 < w i)
    {s : Set (Vec m)} (hs : s ⊆ orth m) :
    IntegrableOn (fun x ↦ Real.exp (-t * (w ⬝ᵥ x))) s := by
  suffices IntegrableOn (fun x ↦ Real.exp (-t * (w ⬝ᵥ x))) (orth m) from this.mono_set hs
  by_contra h
  have hz : lap t w (orth m) = 0 := integral_undef h
  rw [orth_eval ht w hw] at hz
  exact (div_pos (Finset.prod_pos (fun i _ ↦ inv_pos.mpr (hw i))) (pow_pos ht _)).ne' hz

lemma change_vars (M : Mat m) (hd : M.det ≠ 0) (t : ℝ) (w : Vec m) (s : Set (Vec m)) :
    lap t w s = |M.det| * lap t (w ᵥ* M) (M.mulVec ⁻¹' s) := by
  have hu : IsUnit M := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  let e := LinearEquiv.ofBijective M.toLin'
    ⟨mulVec_injective_iff_isUnit.mpr hu, mulVec_surjective_iff_isUnit.mpr hu⟩
  have hm := setIntegral_map_equiv (μ := volume)
    e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    (fun x ↦ Real.exp (-t * (w ⬝ᵥ x))) s
  change (∫ x in s, Real.exp (-t * (w ⬝ᵥ x)) ∂Measure.map M.toLin' volume) =
    ∫ x in M.mulVec ⁻¹' s, Real.exp (-t * (w ⬝ᵥ (M *ᵥ x))) at hm
  have hdet : LinearMap.det M.toLin' ≠ 0 := by rwa [LinearMap.det_toLin']
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
    LinearMap.det_toLin', Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv] at hm
  simp_rw [dotProduct_mulVec] at hm
  unfold lap
  rw [← hm, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hd), one_mul]

def pr (i : Fin m) : Vec m →ₗ[ℝ] ℝ := LinearMap.proj i

/- 比较两个不同的线性形式。两块都保留等号，重叠部分属于真子空间。 -/
lemma split_lap (ht : 0 < t) {w : Vec m} (hw : ∀ i, 0 < w i)
    {s : Set (Vec m)} (hs : s ⊆ orth m) (a b : Vec m →ₗ[ℝ] ℝ)
    (z : Vec m) (hne : a z ≠ b z) :
    lap t w s = lap t w ({x | a x ≤ b x} ∩ s) + lap t w ({x | b x ≤ a x} ∩ s) := by
  have hk : LinearMap.ker (a - b) ≠ ⊤ := by
    intro h
    have hz : z ∈ LinearMap.ker (a - b) := h.symm ▸ Submodule.mem_top
    exact hne (sub_eq_zero.mp (LinearMap.mem_ker.mp hz))
  have hae : ∀ᵐ x ∂(volume : Measure (Vec m)), a x ≠ b x := by
    have hb := Measure.addHaar_submodule volume _ hk
    rw [ae_iff]
    convert hb using 2
    ext x
    simp [LinearMap.mem_ker, sub_eq_zero]
  have hm := measurableSet_le a.continuous_of_finiteDimensional.measurable
    b.continuous_of_finiteDimensional.measurable
  have h := integral_add_compl hm (lap_int ht hw hs)
  rw [Measure.restrict_restrict hm, Measure.restrict_restrict hm.compl] at h
  unfold lap
  rw [← h]
  congr 1
  apply setIntegral_congr_set
  filter_upwards [hae] with x hx
  apply propext
  change ((¬ a x ≤ b x) ∧ x ∈ s) ↔ (b x ≤ a x ∧ x ∈ s)
  rw [not_le, lt_iff_le_and_ne, and_iff_left hx.symm]

/- 逐行处理约束。剪切后用行向量右乘同一矩阵，同时更新指数中的权重。 -/
def region (rs : List (Vec m)) : Set (Vec m) :=
  {x | x ∈ orth m ∧ ∀ r ∈ rs, 0 ≤ r ⬝ᵥ x}

lemma region_sub (rs : List (Vec m)) : region rs ⊆ orth m := fun _ h ↦ h.1

lemma shear_x (i j : Fin m) (c : ℝ) (x : Vec m) (k : Fin m) :
    (transvection i j c *ᵥ x) k = x k + if k = i then c * x j else 0 := by
  simp [transvection, add_mulVec, single_mulVec, Function.update_apply]

lemma shear_row (i j : Fin m) (c : ℝ) (r : Vec m) (k : Fin m) :
    (r ᵥ* transvection i j c) k = r k + if k = j then c * r i else 0 := by
  rw [← mulVec_transpose, transvection, transpose_add, transpose_one, transpose_single]
  exact shear_x j i c r k

lemma shear_part (rs : List (Vec m)) (w : Vec m) {i j : Fin m} (hij : i ≠ j)
    {c : ℝ} (hc : 0 < c) :
    lap t w ({x | c * x j ≤ x i} ∩ region rs) =
      lap t (w ᵥ* transvection i j c) (region (rs.map (· ᵥ* transvection i j c))) := by
  rw [change_vars (transvection i j c) (by rw [det_transvection_of_ne i j hij]; norm_num),
    det_transvection_of_ne i j hij, abs_one, one_mul]
  congr 1
  ext x
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, region, mem_orth, List.forall_mem_map,
    dotProduct_mulVec, shear_x, if_neg hij.symm, if_true, add_zero, le_add_iff_nonneg_left]
  constructor
  · rintro ⟨hi, h, hr⟩
    refine ⟨fun k ↦ ?_, hr⟩
    by_cases hk : k = i
    · exact hk.symm ▸ hi
    · simpa [hk] using h k
  · rintro ⟨h, hr⟩
    refine ⟨h i, fun k ↦ ?_, hr⟩
    split
    · exact add_nonneg (h k) (mul_nonneg hc.le (h j))
    · simpa using h k

lemma bisect (ht : 0 < t) (rs : List (Vec m)) {w : Vec m} (hw : ∀ i, 0 < w i)
    {i j : Fin m} (hij : i ≠ j) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (he : c⁻¹ = d) :
    lap t w (region rs) =
      lap t (w ᵥ* transvection i j c) (region (rs.map (· ᵥ* transvection i j c))) +
      lap t (w ᵥ* transvection j i d) (region (rs.map (· ᵥ* transvection j i d))) := by
  rw [← shear_part rs w hij hc, ← shear_part rs w hij.symm hd]
  have heq : {x : Vec m | d * x i ≤ x j} = {x | x i ≤ c * x j} := by
    ext x
    simp only [mem_ofPred_eq, ← he, inv_mul_le_iff₀ hc]
  rw [heq]
  exact split_lap ht hw (region_sub rs) (c • pr j) (pr i) (Pi.single i 1)
    (by simp [pr, hij.symm])

lemma drop_nonneg (r : Vec m) (rs : List (Vec m)) (hr : ∀ i, 0 ≤ r i) :
    region (r :: rs) = region rs := by
  ext x
  simp only [region, mem_ofPred_eq, List.forall_mem_cons]
  constructor
  · exact fun h ↦ ⟨h.1, h.2.2⟩
  rintro ⟨hx, hs⟩
  exact ⟨hx, Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hr i) ((mem_orth x).mp hx i)), hs⟩

lemma null_branch (r : Vec m) (rs : List (Vec m)) (hr : ∀ i, r i ≤ 0)
    {j : Fin m} (hj : r j < 0) (w : Vec m) : lap t w (region (r :: rs)) = 0 := by
  have hn : volume (region (r :: rs)) = 0 := by
    refine measure_mono_null ?_ (Measure.pi_hyperplane (fun _ : Fin m ↦ (volume : Measure ℝ)) j 0)
    intro x hx
    have hx' := (mem_orth x).mp hx.1
    change x j = 0
    by_contra h
    have hlt : r ⬝ᵥ x < ∑ _i : Fin m, (0 : ℝ) :=
      Finset.sum_lt_sum (fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hr i) (hx' i))
        ⟨j, Finset.mem_univ _, mul_neg_of_neg_of_pos hj (lt_of_le_of_ne (hx' j) (Ne.symm h))⟩
    rw [Finset.sum_const_zero] at hlt
    exact hlt.not_ge (hx.2 r (List.mem_cons_self ..))
  simp [lap, Measure.restrict_eq_zero.mpr hn]

/- 约束及列和的计算全部在 ℚ 上进行。下面验证一次列更新在嵌入 ℝ
之后与积分换元中的矩阵乘法相同。 -/
def liftRow (v : Row m) : Vec m := fun i ↦ (v i : ℝ)

lemma lift_shear (v : Row m) (i j : Fin m) (c : ℚ) :
    liftRow (shear i j c v) = liftRow v ᵥ* transvection i j (c : ℝ) := by
  ext k
  rw [shear_row]
  by_cases h : k = j
  · subst k
    simp [liftRow, shear]
  · simp [liftRow, shear, h]

lemma lift_map (rs : List (Row m)) (i j : Fin m) (c : ℚ) :
    (rs.map (shear i j c)).map liftRow =
      (rs.map liftRow).map (· ᵥ* transvection i j (c : ℝ)) := by
  simp only [List.map_map, Function.comp_def, lift_shear]

lemma shear_pos {i j : Fin m} {c : ℚ} {w : Row m} (hw : ∀ i, 0 < w i) (hc : 0 < c) :
    ∀ k, 0 < shear i j c w k := by
  intro k
  by_cases hk : k = j
  · subst k
    simpa [shear] using add_pos (hw j) (mul_pos hc (hw i))
  · simpa [shear, hk] using hw k

lemma bisect_rat (ht : 0 < t) (rs : List (Row m)) {w : Row m} (hw : ∀ i, 0 < w i)
    {i j : Fin m} (hij : i ≠ j) {c d : ℚ} (hc : 0 < c) (hd : 0 < d) (he : c⁻¹ = d) :
    lap t (liftRow w) (region (rs.map liftRow)) =
      lap t (liftRow (shear i j c w)) (region ((rs.map (shear i j c)).map liftRow)) +
      lap t (liftRow (shear j i d w)) (region ((rs.map (shear j i d)).map liftRow)) := by
  rw [lift_map, lift_map, lift_shear, lift_shear]
  exact bisect ht _ (fun k ↦ by simpa [liftRow] using hw k) hij (by exact_mod_cast hc)
    (by exact_mod_cast hd) (by exact_mod_cast he)

lemma lift_triangle (i j k : Fin m) :
    liftRow (Pi.single i 1 + Pi.single j 1 - Pi.single k 1) =
      Pi.single i 1 + Pi.single j 1 - Pi.single k 1 := by
  ext a
  simp [liftRow, Pi.single_apply]
  split_ifs <;> norm_num

def nz (r : Row m) := Finset.univ.filter fun i ↦ r i ≠ 0

lemma fewer {r : Row m} {i j : Fin m} (hi : r i ≠ 0) (hj : r j ≠ 0) :
    (nz (shear i j (-r j / r i) r)).card < (nz r).card := by
  apply Finset.card_lt_card
  have sub : nz (shear i j (-r j / r i) r) ⊆ nz r := by
    intro k
    by_cases hk : k = j
    · subst k
      simp [nz, hj]
    · intro hz
      have h := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [shear, hk] using h⟩
  apply (Finset.ssubset_iff_of_subset sub).mpr
  exact ⟨j, by simp [nz, hj], by simp [nz, shear, div_mul_cancel₀ _ hi]⟩

/- 首行只需按非零元个数再加一次删除计费，以后的每行按 m + 1 计。
每一步严格下降，所以 metricWeights 给出的递归深度足以到达全部叶子。 -/
def cost : List (Row m) → ℕ
  | [] => 0
  | r :: rs => (m + 1) * rs.length + (nz r).card + 1

lemma cost_le (rs : List (Row m)) : cost rs ≤ (m + 1) * rs.length := by
  cases rs with
  | nil => simp [cost]
  | cons r rs =>
    have h : (nz r).card ≤ m := by simpa using Finset.card_le_univ (nz r)
    simp only [cost, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

lemma cone_rows (n : ℕ) : metricCone n = region ((triangleRows n).map liftRow) := by
  ext x
  simp only [metricCone, region, mem_ofPred_eq, mem_orth, triangleRows, List.forall_mem_map,
    List.forall_mem_flatMap,
    List.mem_finRange, forall_true_left]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro k
  by_cases hij : i < j <;> by_cases hjk : j < k <;>
    simp [hij, hjk, lift_triangle, sub_dotProduct, add_dotProduct, single_dotProduct]

/- 初始权重可以是任意正有理向量，从而同一分解也适用于各边速率
不相等但成有理比的指数积分。 -/
lemma evaluate (ht : 0 < t) (fuel : ℕ) (rs : List (Row m)) (w : Row m)
    (hw : ∀ i, 0 < w i) (hf : cost rs < fuel) :
    lap t (liftRow w) (region (rs.map liftRow)) =
      (((weights fuel rs w).map (fun v ↦ ∏ i, (v i)⁻¹)).sum : ℚ) / (t ^ m : ℝ) := by
  induction fuel generalizing rs w with
  | zero => omega
  | succ k ih =>
    cases rs with
    | nil =>
      have he : region ([] : List (Vec m)) = orth m := by ext; simp [region]
      rw [List.map_nil, he, orth_eval ht _ (fun i ↦ by simpa [liftRow] using hw i)]
      simp [weights, liftRow]
    | cons r rs =>
      rw [weights]
      by_cases hn : (Finset.univ.filter fun j ↦ r j < 0).Nonempty
      · rw [dif_pos hn]
        let j := Finset.min' _ hn
        have hj : r j < 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2
        by_cases hp : (Finset.univ.filter fun i ↦ 0 < r i).Nonempty
        · rw [dif_pos hp]
          let i := Finset.min' _ hp
          have hi : 0 < r i := (Finset.mem_filter.mp (Finset.min'_mem _ hp)).2
          have hij : i ≠ j := by intro h; rw [h] at hi; exact hj.not_ge hi.le
          have hc := div_pos (neg_pos.mpr hj) hi
          have hd := div_pos_of_neg_of_neg (neg_lt_zero.mpr hi) hj
          have he : (-r j / r i)⁻¹ = -r i / r j := by rw [inv_div, div_neg, neg_div]
          have bound {a b : Fin m} (ha : r a ≠ 0) (hb : r b ≠ 0) :
              cost ((r :: rs).map (shear a b (-r b / r a))) < k := by
            have h := fewer ha hb
            simp only [cost, List.map_cons, List.length_map] at hf ⊢
            omega
          dsimp only
          rw [bisect_rat ht (r :: rs) hw hij hc hd he,
            ih _ _ (shear_pos hw hc) (bound hi.ne' hj.ne),
            ih _ _ (shear_pos hw hd) (bound hj.ne hi.ne'),
            List.map_append, List.sum_append, Rat.cast_add, add_div]
        · rw [dif_neg hp]
          have hnp (i : Fin m) : r i ≤ 0 := le_of_not_gt fun h ↦
            hp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          have hr : ∀ i, liftRow r i ≤ 0 := fun i ↦ by simpa [liftRow] using hnp i
          have hj' : liftRow r j < 0 := by simpa [liftRow] using hj
          simp [null_branch (liftRow r) (rs.map liftRow) hr hj' (liftRow w)]
      · rw [dif_neg hn]
        have hnn (i : Fin m) : 0 ≤ r i := le_of_not_gt fun h ↦
          hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        have hr : ∀ i, 0 ≤ liftRow r i := fun i ↦ by simpa [liftRow] using hnn i
        rw [List.map_cons, drop_nonneg _ _ hr]
        apply ih _ _ hw
        have := cost_le rs
        simp only [cost] at hf
        omega

lemma as_lap (n : ℕ) (t : ℝ) :
    exponentialIntegral n t = lap t (fun _ ↦ 1) (metricCone n) := by
  simp [exponentialIntegral, lap, dotProduct]

lemma general_eval (ht : 0 < t) (n : ℕ) : exponentialIntegral n t =
    (coefficient n : ℝ) / t ^ (n.choose 2) := by
  rw [as_lap, cone_rows]
  have h := evaluate ht _ (triangleRows n) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (Nat.lt_succ_of_le (cost_le _))
  have h1 : liftRow (fun _ : Fin (n.choose 2) ↦ 1) = fun _ ↦ 1 := by ext; simp [liftRow]
  rw [h1] at h
  exact h

/- 三点和四点的直接求值。各列表示一个割的距离向量。 -/
abbrev C3 : Set (Vec 3) := metricCone 3
abbrev C4 : Set (Vec 6) := metricCone 4

def cut3 : Mat 3 := !![1,1,0; 1,0,1; 0,1,1]

lemma mem_three (x : Vec 3) :
    x ∈ C3 ↔ (∀ i, 0 ≤ x i) ∧
      x 0 ≤ x 1 + x 2 ∧ x 1 ≤ x 0 + x 2 ∧ x 2 ≤ x 0 + x 1 := by
  change (_ ∧ _) ↔ _
  refine and_congr Iff.rfl ?_
  simp +decide [Fin.forall_fin_succ]
  rfl

lemma pre_three : cut3.mulVec ⁻¹' C3 = orth 3 := by
  ext x
  rw [mem_preimage, mem_three, mem_orth]
  norm_num [Fin.forall_fin_succ, cut3, mulVec, dotProduct, Fin.sum_univ_succ, cons_val_two]
  constructor <;> intro h <;> obtain ⟨_, _⟩ := h <;> repeat' apply And.intro
  all_goals linarith

lemma three_eval (ht : 0 < t) : exponentialIntegral 3 t = 1 / (4 * t ^ 3) := by
  have det : cut3.det = -2 := by
    norm_num [cut3, det_fin_three, cons_val_two]
  have wt : (fun _ ↦ (1 : ℝ)) ᵥ* cut3 = fun _ ↦ (2 : ℝ) := by
    ext i
    fin_cases i <;> norm_num [cut3, vecMul, dotProduct, Fin.sum_univ_succ]
  rw [as_lap]
  change lap t (fun _ ↦ 1) C3 = _
  rw [change_vars cut3 (by rw [det]; norm_num), pre_three, wt,
    orth_eval ht _ (by intro; norm_num), det]
  norm_num [Fin.prod_univ_succ]
  ring

def cut4 : Mat 6 := !![1,1,0,0,1,1;
                       1,0,1,0,0,1;
                       0,1,1,0,1,0;
                       1,0,0,1,1,0;
                       0,1,0,1,0,1;
                       0,0,1,1,1,1]

lemma mem_four (x : Vec 6) :
    x ∈ C4 ↔ (∀ i, 0 ≤ x i) ∧
      (x 0 ≤ x 1 + x 2 ∧ x 1 ≤ x 0 + x 2 ∧ x 2 ≤ x 0 + x 1) ∧
      (x 0 ≤ x 3 + x 4 ∧ x 3 ≤ x 0 + x 4 ∧ x 4 ≤ x 0 + x 3) ∧
      (x 1 ≤ x 3 + x 5 ∧ x 3 ≤ x 1 + x 5 ∧ x 5 ≤ x 1 + x 3) ∧
      (x 2 ≤ x 4 + x 5 ∧ x 4 ≤ x 2 + x 5 ∧ x 5 ≤ x 2 + x 4) := by
  change (_ ∧ _) ↔ _
  refine and_congr Iff.rfl ?_
  simp +decide [Fin.forall_fin_succ, and_assoc]
  rfl

/- 用三角分解核对六阶行列式。 -/
set_option maxHeartbeats 1200000 in
lemma det_four : |cut4.det| = 8 := by
  let L : Mat 6 := !![1,0,0,0,0,0;
                      1,1,0,0,0,0;
                      0,-1,1,0,0,0;
                      1,1,-1/2,1,0,0;
                      0,-1,1/2,1,1,0;
                      0,0,1/2,1,0,1]
  let U : Mat 6 := !![1,1,0,0,1,1;
                      0,-1,1,0,-1,0;
                      0,0,2,0,0,0;
                      0,0,0,1,1,-1;
                      0,0,0,0,-2,2;
                      0,0,0,0,0,2]
  have hl : L.IsLowerTriangular := by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | rfl | revert h; decide
  have hu : U.IsUpperTriangular := by
    intro i j h
    change j < i at h
    fin_cases i <;> fin_cases j <;> first | rfl | revert h; decide
  have h : cut4 = L * U := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cut4, L, U, mul_apply, Fin.sum_univ_succ]
  rw [h, det_mul, det_of_isLowerTriangular L hl, det_of_isUpperTriangular hu]
  norm_num [L, U, Fin.prod_univ_succ]

def peak (s : Set (Vec m)) (a b c : Vec m →ₗ[ℝ] ℝ) :=
  {x | b x ≤ a x} ∩ ({x | c x ≤ a x} ∩ s)

lemma split_three (ht : 0 < t) (w : Vec m) (hw : ∀ i, 0 < w i)
    (s : Set (Vec m)) (hs : s ⊆ orth m) (a b c : Vec m →ₗ[ℝ] ℝ)
    (z u : Vec m) (hab : a z ≠ b z) (hca : c z ≠ a z) (hcb : c u ≠ b u) :
    lap t w s = lap t w (peak s a b c) + lap t w (peak s b a c) +
      lap t w (peak s c a b) := by
  let A := {x | a x ≤ b x} ∩ s
  let B := {x | b x ≤ a x} ∩ s
  have hA : A ⊆ orth m := fun _ hx ↦ hs hx.2
  have hB : B ⊆ orth m := fun _ hx ↦ hs hx.2
  have hC : peak s c a b ⊆ orth m := fun _ hx ↦ hs hx.2.2
  have h₁ : {x | c x ≤ b x} ∩ A = peak s b a c := by
    ext; simp [peak, A, and_left_comm]
  have h₂ : {x | c x ≤ a x} ∩ B = peak s a b c := by
    ext; simp [peak, B, and_left_comm]
  have h₃ : {x | b x ≤ c x} ∩ A = {x | a x ≤ b x} ∩ peak s c a b := by
    ext x
    simp only [A, peak, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.2.1, h.2.1.trans h.1, h.1, h.2.2⟩,
      fun h ↦ ⟨h.2.2.1, h.1, h.2.2.2⟩⟩
  have h₄ : {x | a x ≤ c x} ∩ B = {x | b x ≤ a x} ∩ peak s c a b := by
    ext x
    simp only [B, peak, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.2.1, h.1, h.2.1.trans h.1, h.2.2⟩,
      fun h ↦ ⟨h.2.1, h.1, h.2.2.2⟩⟩
  rw [split_lap ht hw hs a b z hab, split_lap ht hw hA c b u hcb,
    split_lap ht hw hB c a z hca, h₁, h₂, h₃, h₄, split_lap ht hw hC a b z hab]
  ring

/- p, q, r 是三对对边的距离和。取其中最大的一对，
四个单点割和另外两个二二割就是对应锥的生成元。 -/
def p : Vec 6 →ₗ[ℝ] ℝ := pr 0 + pr 5
def q : Vec 6 →ₗ[ℝ] ℝ := pr 1 + pr 4
def r : Vec 6 →ₗ[ℝ] ℝ := pr 2 + pr 3

lemma at_five (a : ℝ) (v : Vec 5) : vecCons a v 5 = v 4 := rfl

lemma apply_four (x : Vec 6) :
    cut4 *ᵥ x = ![x 0 + x 1 + x 4 + x 5, x 0 + x 2 + x 5, x 1 + x 2 + x 4,
      x 0 + x 3 + x 4, x 1 + x 3 + x 5, x 2 + x 3 + x 4 + x 5] := by
  ext i
  fin_cases i <;> norm_num [cut4, mulVec, dotProduct, Fin.sum_univ_succ, add_assoc] <;> rfl

set_option maxHeartbeats 800000 in
lemma pre_four : cut4.mulVec ⁻¹' peak C4 p q r = orth 6 := by
  ext x
  simp only [mem_preimage, peak, mem_inter_iff, mem_ofPred_eq, mem_four, mem_orth, apply_four]
  simp [p, q, r, pr, Fin.forall_fin_succ, at_five, cons_val_two, cons_val_three, cons_val_four]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

lemma first_sector (ht : 0 < t) : lap t (fun _ ↦ 1) (peak C4 p q r) = 1 / (162 * t ^ 6) := by
  have hd : cut4.det ≠ 0 := abs_ne_zero.mp (by rw [det_four]; norm_num)
  have wt : (fun _ ↦ (1 : ℝ)) ᵥ* cut4 = ![3,3,3,3,4,4] := by
    ext i
    fin_cases i <;> norm_num [cut4, vecMul, dotProduct, Fin.sum_univ_succ]
  rw [change_vars cut4 hd, pre_four, wt, orth_eval ht _ (by intro i; fin_cases i <;> norm_num),
    det_four]
  norm_num [Fin.prod_univ_succ]
  ring

lemma relabel (σ : Equiv.Perm (Fin m)) (s : Set (Vec m)) :
    lap t (fun _ ↦ 1) s = lap t (fun _ ↦ 1) {x | x ∘ σ ∈ s} := by
  have hd : |(σ.permMatrix ℝ).det| = 1 := by
    rw [det_permutation]
    exact_mod_cast Equiv.Perm.sign_abs σ
  rw [change_vars (σ.permMatrix ℝ) (abs_ne_zero.mp (by rw [hd]; norm_num)), hd, one_mul,
    vecMul_permMatrix]
  have heq : (σ.permMatrix ℝ).mulVec ⁻¹' s = {x | x ∘ σ ∈ s} := by
    ext; simp [permMatrix_mulVec]
  rw [heq]
  rfl

set_option maxHeartbeats 600000 in
lemma second_eq :
    lap t (fun _ ↦ 1) (peak C4 q p r) = lap t (fun _ ↦ 1) (peak C4 p q r) := by
  rw [relabel (Equiv.swap 0 1 * Equiv.swap 4 5)]
  congr 1
  ext x
  simp only [mem_ofPred_eq, peak, mem_inter_iff, mem_four]
  simp +decide [p, q, r, pr, Fin.forall_fin_succ, Equiv.swap_apply_def, add_comm]
  tauto

set_option maxHeartbeats 600000 in
lemma third_eq :
    lap t (fun _ ↦ 1) (peak C4 r p q) = lap t (fun _ ↦ 1) (peak C4 p q r) := by
  rw [relabel (Equiv.swap 0 2 * Equiv.swap 3 5)]
  congr 1
  ext x
  simp only [mem_ofPred_eq, peak, mem_inter_iff, mem_four]
  simp +decide [p, q, r, pr, Fin.forall_fin_succ, Equiv.swap_apply_def, add_comm]
  tauto

lemma four_eval (ht : 0 < t) : exponentialIntegral 4 t = 1 / (54 * t ^ 6) := by
  have hs : C4 ⊆ orth 6 := fun x hx ↦ (mem_orth x).mpr ((mem_four x).mp hx).1
  rw [as_lap]
  change lap t (fun _ ↦ 1) C4 = _
  rw [split_three ht _ (fun _ ↦ zero_lt_one) C4 hs p q r
    (Pi.single 0 1) (Pi.single 1 1)
    (by simp +decide [p, q, pr]) (by simp +decide [p, r, pr]) (by simp +decide [r, q, pr]),
    second_eq, third_eq, first_sector ht]
  ring

end MetricIntegration

theorem OMA.solution : type_of% @OMA.S_mo_10885_c2.main := by
  intro t ht
  exact ⟨MetricIntegration.general_eval ht, MetricIntegration.three_eval ht,
    MetricIntegration.four_eval ht⟩

end
