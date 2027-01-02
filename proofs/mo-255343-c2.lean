import OMAStatements.S_mo_255343_c2

/-!
离散绕数证明。三角形窗的平移差平方和给出二次误差，而自相关
条件保证每个取样都在闭单位圆盘内。用单位根正交性计算相邻点
乘积减一的和，再用主值对数的二次余项估计求出总转角。
-/

noncomputable section
open Filter Topology Finset Complex
open scoped Real ComplexConjugate
open OMA.S_mo_255343_c2

namespace DiscreteTurn

private abbrev box (r : ℤ) := Icc (-r) r
private abbrev win (N : ℕ) := box (2 * N)
private abbrev band (N : ℕ) := box (4 * N)
private abbrev size (N : ℕ) := 10 * N
private def D (N : ℕ) : ℝ := ∑ i ∈ win N, tent N i ^ 2
private def C (N : ℕ) (n : ℤ) : ℝ := ∑ i ∈ win N, tent N i * tent N (i+n)

private lemma shift_sum {α : Type} {s t : Finset ℤ} (k : ℤ) (f : ℤ → α) [AddCommMonoid α]
    (h : ∀ j ∈ t, j - k ∈ s) (hz : ∀ j ∉ t, f j = 0) :
    ∑ i ∈ s, f (i+k) = ∑ j ∈ t, f j := by
  rw [← sum_image (f := f) (g := fun i => i + k) (by
    intro i _ j _ e
    exact add_right_cancel e)]
  symm
  apply sum_subset
  · intro j hj
    exact mem_image.mpr ⟨j-k, h j hj, sub_add_cancel _ _⟩
  · exact fun j _ hj => hz j hj

private lemma tent_zero {N : ℕ} {j : ℤ} (hj : j ∉ win N) : tent N j = 0 := by
  simp only [win, box, mem_Icc] at hj
  apply max_eq_right
  rw [sub_nonpos, ← Int.cast_abs]
  exact_mod_cast (show 2 * (N : ℤ) ≤ |j| by rw [le_abs]; omega)

private lemma weight_zero {N : ℕ} {n : ℤ} (hn : n ∉ band N) : weight N n = 0 := by
  change C N n / D N = 0
  have h : C N n = 0 := by
    apply sum_eq_zero
    intro i hi
    have h' : i+n ∉ win N := by
      simp only [win, band, box, mem_Icc] at *
      omega
    rw [tent_zero h', mul_zero]
  rw [h, zero_div]

private lemma D_lower (N : ℕ) : (N : ℝ)^3 ≤ D N := by
  calc
    _ = ∑ _i ∈ Icc (1 : ℤ) (N : ℤ), (N : ℝ)^2 := by
      rw [sum_const, Int.card_Icc]
      simp
      ring
    _ ≤ ∑ i ∈ Icc (1 : ℤ) (N : ℤ), tent N i ^ 2 := by
      apply sum_le_sum
      intro i hi
      have hi' : |(i : ℝ)| ≤ (N : ℝ) := by
        rw [← Int.cast_abs]
        simp only [mem_Icc] at hi
        exact_mod_cast (show |i| ≤ (N : ℤ) by rw [abs_le]; omega)
      exact pow_le_pow_left₀ (by positivity) (le_max_of_le_left (by linarith)) _
    _ ≤ D N := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [win, box, mem_Icc] at *
        omega
      · exact fun i _ _ => sq_nonneg _

private lemma D_pos {N : ℕ} (hN : 0 < N) : 0 < D N :=
  lt_of_lt_of_le (by positivity) (D_lower N)

/- 将窗函数与其平移之差的平方展开。每一项至多为 n²，只有 O(N) 项。 -/
private lemma diff_bound {N : ℕ} {n : ℤ} (hN : 0 < N) (hn : n ∈ band N) :
    0 ≤ 2 * (D N - C N n) ∧ 2 * (D N - C N n) ≤ 13 * N * |(n : ℝ)|^2 := by
  let s := box (6 * (N : ℤ))
  have sub : win N ⊆ s := by
    intro i hi
    simp only [win, box, s, mem_Icc] at *
    omega
  have h₁ : ∑ i ∈ s, tent N i ^ 2 = D N :=
    (sum_subset sub (fun i _ hi => by simp [tent_zero hi])).symm
  have h₂ : ∑ i ∈ s, tent N (i+n) ^ 2 = D N := by
    apply shift_sum n (fun i => tent N i ^ 2) (t := win N)
    · intro i hi
      simp only [win, band, box, s, mem_Icc] at *
      omega
    · intro i hi
      simp [tent_zero hi]
  have h₃ : ∑ i ∈ s, tent N i * tent N (i+n) = C N n :=
    (sum_subset sub (fun i _ hi => by simp [tent_zero hi])).symm
  have he : 2 * (D N - C N n) = ∑ i ∈ s, (tent N i - tent N (i+n)) ^ 2 := by
    simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, h₁, h₂, h₃]
    ring
  rw [he]
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  calc
    _ ≤ ∑ _i ∈ s, |(n : ℝ)| ^ 2 := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs (tent N i - _)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      unfold tent
      push_cast
      apply (abs_max_sub_max_le_abs _ _ _).trans
      rw [sub_sub_sub_cancel_left]
      simpa using (abs_abs_sub_abs_le_abs_sub ((i : ℝ) + n) (i : ℝ))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simp only [s, box, Int.card_Icc]
      exact_mod_cast (show (6 * (N : ℤ) + 1 - -(6 * (N : ℤ))).toNat ≤ 13 * N by omega)

/- 前一个上界用于固定频率下取极限，后一个用于控制整个双边级数。 -/
private lemma weight_est {N : ℕ} (hN : 0 < N) (n : ℤ) :
    0 ≤ 1 - weight N n ^ 2 ∧
    (size N : ℝ) * (1 - weight N n ^ 2) ≤ 130 * |(n : ℝ)|^2 / N ∧
    (size N : ℝ) * (1 - weight N n ^ 2) ≤ 520 * |(n : ℝ)| := by
  have hR : 0 < (N : ℝ) := by positivity
  have hL : (size N : ℝ) = 10 * N := by simp [size]
  rw [hL]
  by_cases hn : n ∈ band N
  · obtain ⟨hl, hu⟩ := diff_bound hN hn
    have hd := D_pos hN
    have hc : 0 ≤ C N n := sum_nonneg fun i _ =>
      mul_nonneg (le_max_right _ _) (le_max_right _ _)
    have hw : weight N n ≤ 1 := (div_le_one hd).mpr (by change C N n ≤ D N; linarith)
    have hw' : 0 ≤ weight N n := div_nonneg hc hd.le
    have he : 10 * (N : ℝ) * (1 - weight N n ^ 2) ≤ 130 * |(n : ℝ)|^2 / N := by
      apply (mul_le_mul_iff_right₀ hd).mp
      rw [← mul_div_assoc, le_div_iff₀ hR]
      have hid : D N * weight N n = C N n := mul_div_cancel₀ _ hd.ne'
      calc
        _ ≤ 10 * (N : ℝ) ^ 2 * (2 * (D N - C N n)) := by
          rw [← hid]
          nlinarith only [mul_nonneg (show 0 ≤ 10 * (N : ℝ)^2 * D N by positivity)
            (sq_nonneg (1 - weight N n))]
        _ ≤ 10 * (N : ℝ)^2 * (13 * N * |(n : ℝ)|^2) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
        _ ≤ _ := by
          nlinarith only [mul_le_mul_of_nonneg_right (D_lower N)
            (show 0 ≤ 130 * |(n : ℝ)|^2 by positivity)]
    refine ⟨by nlinarith, he, he.trans ?_⟩
    rw [div_le_iff₀ hR]
    have hh : |(n : ℝ)| ≤ 4 * N := by
      rw [← Int.cast_abs]
      simp only [band, box, mem_Icc] at hn
      exact_mod_cast (show |n| ≤ 4 * (N : ℤ) by rw [abs_le]; omega)
    nlinarith [abs_nonneg (n : ℝ)]
  · rw [weight_zero hn]
    have hh : 4 * (N : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      simp only [band, box, mem_Icc] at hn
      exact_mod_cast (show 4 * (N : ℤ) ≤ |n| by rw [le_abs]; omega)
    refine ⟨by norm_num, (le_div_iff₀ hR).mpr ?_, by linarith⟩
    nlinarith

private def Corr (a : ℤ → ℂ) : Prop :=
  ∀ k : ℤ, HasSum (fun n : ℤ => a n * conj (a (n+k))) (if k = 0 then 1 else 0)

/- 将平方展开，利用自相关条件消去所有交叉项。这里只需交换有限和与收敛级数。 -/
private lemma energy {a : ℤ → ℂ} (ha : Corr a) (s : Finset ℤ) (x : ℤ → ℂ) :
    HasSum (fun k : ℤ => ‖∑ j ∈ s, x j * a (j-k)‖ ^ 2) (∑ j ∈ s, ‖x j‖ ^ 2) := by
  have h (j l : ℤ) :
      HasSum (fun k : ℤ => x j * a (j-k) * conj (x l * a (l-k)))
        (if j = l then ((‖x j‖ ^ 2 : ℝ) : ℂ) else 0) := by
    have h' := ((Equiv.subLeft j).hasSum_iff.mpr (ha (l-j))).mul_left (x j * conj (x l))
    convert h' using 1
    · rfl
    · funext k
      simp only [Function.comp_apply, Equiv.subLeft_apply, map_mul,
        show j-k+(l-j) = l-k by omega]
      ring
    · by_cases e : j = l
      · subst l
        simp [Complex.mul_conj, normSq_eq_norm_sq]
      · simp [e, sub_ne_zero.mpr (Ne.symm e)]
  have ht := hasSum_sum (s := s) fun j _ => hasSum_sum (s := s) fun l _ => h j l
  convert reCLM.hasSum ht using 1
  · funext k
    simp only [reCLM_apply]
    rw [← Complex.normSq_eq_norm_sq, ← ofReal_re (normSq _), ← Complex.mul_conj,
      map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  · simp [reCLM_apply, -ofReal_pow]

/- 令 xⱼ 为三角形窗乘以 zʲ。多项式乘以归一化分母 D 后等于 ∑ conj(xₖ) bₖ，
其中 b 是 x 与反射数列的卷积。对这个有限和应用 Cauchy–Schwarz 不等式。 -/
private lemma polynomial_le {a : ℤ → ℂ} (ha : Corr a) {N : ℕ} (hN : 0 < N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ n ∈ band N, (weight N n : ℂ) * a n * z ^ n‖ ≤ 1 := by
  let x (i : ℤ) := (tent N i : ℂ) * z ^ i
  let b (k : ℤ) := ∑ j ∈ win N, x j * a (j-k)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
  have hx (i : ℤ) : ‖x i‖ = tent N i := by
    have h : 0 ≤ tent N i := le_max_right _ _
    simp [x, norm_zpow, hz, abs_of_nonneg h]
  have hD : ∑ j ∈ win N, ‖x j‖ ^ 2 = D N := by simp_rw [hx]; rfl
  have hb : HasSum (fun k : ℤ => ‖b k‖ ^ 2) (D N) := by
    rw [← hD]
    exact energy ha _ x
  have hb' : ∑ k ∈ win N, ‖b k‖ ^ 2 ≤ D N := by
    exact (hb.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq hb.tsum_eq
  have hc : ‖∑ k ∈ win N, conj (x k) * b k‖ ≤ D N := by
    apply (norm_sum_le _ _).trans
    simp only [norm_mul, RCLike.norm_conj]
    have hs := sum_mul_sq_le_sq_mul_sq (win N) (fun k => ‖x k‖) (fun k => ‖b k‖)
    rw [hD] at hs
    have hd := D_pos hN
    nlinarith only [hs, mul_le_mul_of_nonneg_left hb' hd.le, hd,
      sq_nonneg ((∑ k ∈ win N, ‖x k‖ * ‖b k‖) - D N)]
  have hrep (k : ℤ) (hk : k ∈ win N) :
      conj (x k) * b k = ∑ n ∈ band N,
        ((tent N k * tent N (k+n) : ℝ) : ℂ) * a n * z ^ n := by
    have he : b k = ∑ n ∈ band N, x (n+k) * a (n+k-k) := by
      symm
      apply shift_sum k (fun j => x j * a (j-k)) (t := win N)
      · intro j hj
        simp only [win, band, box, mem_Icc] at *
        omega
      · intro j hj
        simp [x, tent_zero hj]
    rw [he, Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    rw [add_sub_cancel_right, show n+k=k+n by omega]
    simp only [x, map_mul, conj_ofReal, map_zpow₀, ← inv_eq_conj hz,
      zpow_add₀ hz0, inv_zpow, ofReal_mul]
    field_simp
  have hmain : (D N : ℂ) * (∑ n ∈ band N, (weight N n : ℂ) * a n * z ^ n) =
      ∑ k ∈ win N, conj (x k) * b k := by
    rw [sum_congr rfl hrep, sum_comm (s := win N), Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum]
    change ↑(D N) * (↑(C N n / D N) * a n * z ^ n) = (C N n : ℂ) * a n * z ^ n
    rw [ofReal_div]
    have hd : (D N : ℂ) ≠ 0 := by exact_mod_cast (D_pos hN).ne'
    field_simp
  rw [← hmain, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D_pos hN)] at hc
  exact (mul_le_mul_iff_right₀ (D_pos hN)).mp (by rwa [mul_one])

private def root (N : ℕ) : ℂ := exp (2 * π * I / (size N : ℂ))

private lemma root_norm (N : ℕ) : ‖root N‖ = 1 := by
  simp [root, norm_exp, div_re]

private lemma root_prim {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (root N) (size N) :=
  isPrimitiveRoot_exp _ (by unfold size; positivity)

private lemma sample_le {a : ℤ → ℂ} (ha : Corr a) {N : ℕ} (hN : 0 < N) (j : ℕ) :
    ‖sample a N j‖ ≤ 1 := by
  have h := polynomial_le ha hN (z := root N ^ j) (by rw [norm_pow, root_norm, one_pow])
  unfold sample
  simp_rw [mul_comm _ (j : ℤ), zpow_mul, zpow_natCast]
  exact h

private lemma sample_eq (a : ℤ → ℂ) (N j : ℕ) :
    sample a N j = ∑ n ∈ band N, (weight N n : ℂ) * a n * (root N ^ n) ^ j := by
  unfold sample
  simp_rw [zpow_mul, zpow_natCast]
  rfl

private lemma periodic (a : ℤ → ℂ) {N : ℕ} (hN : 0 < N) :
    sample a N (size N) = sample a N 0 := by
  rw [sample_eq, sample_eq]
  apply sum_congr rfl
  intro n _
  rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast,
    (root_prim hN).pow_eq_one, one_zpow, pow_zero]

/- 不同频率之差的绝对值至多为 8N，故在 10N 次单位根上没有混叠。 -/
private lemma orth {N : ℕ} (hN : 0 < N) {n m : ℤ}
    (hn : n ∈ band N) (hm : m ∈ band N) :
    ∑ j ∈ range (size N), (root N ^ n * conj (root N ^ m)) ^ j =
      if n = m then (size N : ℂ) else 0 := by
  have hz : root N ≠ 0 := norm_pos_iff.mp (by rw [root_norm]; norm_num)
  have h : ‖root N ^ m‖ = 1 := by rw [norm_zpow, root_norm, one_zpow]
  rw [← inv_eq_conj h, ← div_eq_mul_inv, ← zpow_sub₀ hz]
  split_ifs with e
  · simp [e]
  have hne : root N ^ (n - m) ≠ 1 := by
    rw [Ne, (root_prim hN).zpow_eq_one_iff_dvd]
    intro hd
    apply e
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    simp only [band, box, mem_Icc, size] at *
    omega
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
  rw [mul_geom_sum, ← zpow_natCast, ← zpow_mul, mul_comm (n-m), zpow_mul, zpow_natCast,
    (root_prim hN).pow_eq_one, one_zpow, sub_self]

private lemma edge_sum (a : ℤ → ℂ) {N : ℕ} (hN : 0 < N) :
    ∑ j ∈ range (size N), edge a N j =
      ∑ n ∈ band N, (size N : ℂ) * ((weight N n : ℂ)^2 * root N ^ n) *
        ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
  let c (n : ℤ) := (weight N n : ℂ) * a n
  have he (j : ℕ) : edge a N j = ∑ n ∈ band N, ∑ m ∈ band N,
      (c n * conj (c m) * root N ^ n) * (root N ^ n * conj (root N ^ m)) ^ j := by
    rw [edge, sample_eq, sample_eq, map_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro m _
    change c n * (root N ^ n) ^ (j+1) * conj (c m * (root N ^ m) ^ j) = _
    rw [map_mul, map_pow, mul_pow, pow_succ]
    ring
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [sum_comm, sum_eq_single_of_mem n hn]
  · rw [← Finset.mul_sum, orth hN hn hn, if_pos rfl]
    have hc : c n * conj (c n) = (weight N n : ℂ)^2 * ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
      rw [← normSq_eq_norm_sq, ← mul_conj (a n)]
      simp only [c, map_mul, conj_ofReal]
      ring
    rw [hc]
    ring
  · intro m hm hmn
    rw [← Finset.mul_sum, orth hN hn hm, if_neg (Ne.symm hmn), mul_zero]

private def phase (n : ℤ) : ℂ := n * (2 * π * I)
private def K (N : ℕ) (n : ℤ) : ℂ :=
  size N * ((weight N n : ℂ)^2 * root N ^ n - 1)

private lemma power_exp (N : ℕ) (n : ℤ) :
    root N ^ n = exp (phase n / size N) := by
  rw [phase, mul_div_assoc, exp_int_mul]
  rfl

private lemma loss {N : ℕ} (hN : 0 < N) (n : ℤ) :
    ‖K N n - size N * (root N ^ n - 1)‖ =
      (size N : ℝ) * (1 - weight N n ^ 2) := by
  rw [show K N n - size N * (root N ^ n - 1) =
        -(size N : ℂ) * ↑(1 - weight N n ^ 2 : ℝ) * root N ^ n by
          unfold K
          push_cast
          ring]
  rw [norm_mul, norm_mul, norm_neg, norm_natCast, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_est hN n).1, norm_zpow, root_norm, one_zpow, mul_one]

private lemma K_bound {N : ℕ} (hN : 0 < N) (n : ℤ) :
    ‖K N n‖ ≤ (520 + 2 * ‖(2 * π * I : ℂ)‖) * |(n : ℝ)| := by
  have hM : 0 < (size N : ℝ) := by unfold size; positivity
  have hb : ‖(size N : ℂ) * (root N ^ n - 1)‖ ≤ 2 * ‖phase n‖ := by
    rw [norm_mul, norm_natCast]
    by_cases hp : ‖phase n‖ ≤ (size N : ℝ)
    · rw [power_exp]
      have h : ‖phase n / size N‖ ≤ 1 := by
        rw [norm_div, norm_natCast, div_le_one hM]
        exact hp
      refine (mul_le_mul_of_nonneg_left (norm_exp_sub_one_le h) hM.le).trans ?_
      rw [norm_div, norm_natCast]
      field_simp
      exact le_rfl
    · have ht := norm_sub_le (root N ^ n) 1
      rw [norm_zpow, root_norm, one_zpow, norm_one] at ht
      nlinarith
  have hh := norm_sub_le (K N n - (size N : ℂ) * (root N ^ n - 1))
    (-((size N : ℂ) * (root N ^ n - 1)))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, loss hN] at hh
  rw [phase, norm_mul (n : ℂ), norm_intCast] at hb
  linarith [(weight_est hN n).2.2]

private lemma K_limit (n : ℤ) : Tendsto (fun N : ℕ => K N n) atTop (𝓝 (phase n)) := by
  have hL : Tendsto (fun N : ℕ => (size N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := fun n : ℕ => n)
      (g := size) (by intro N; unfold size; omega) tendsto_id)
  have h₁ : Tendsto (fun N : ℕ => 130 * |(n : ℝ)|^2 / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun N : ℕ => ‖phase n‖ ^ 2 / (size N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := h₁.add h₂
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_gt_atTop 0, hL.eventually (eventually_ge_atTop ‖phase n‖)]
    with N hN hp
  have hM : 0 < (size N : ℝ) := by unfold size; positivity
  have hM' : (size N : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ‖phase n / size N‖ ≤ 1 := by
    rw [norm_div, norm_natCast, div_le_one hM]
    exact hp
  have hd := dist_triangle (K N n) ((size N : ℂ) * (root N ^ n - 1)) (phase n)
  simp only [dist_eq_norm] at hd
  apply hd.trans
  apply add_le_add
  · rw [loss hN]
    exact (weight_est hN n).2.1
  · rw [power_exp, show (size N : ℂ) * (exp (phase n / size N) - 1) - phase n =
        (size N : ℂ) * (exp (phase n / size N) - 1 - phase n / size N) by
          rw [mul_sub _ (_ - 1) (_ / _), mul_div_cancel₀ _ hM'], norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_id_le h) hM.le).trans ?_
    rw [norm_div, norm_natCast]
    field_simp
    exact le_rfl

private def total (a : ℤ → ℂ) (N : ℕ) := ∑ j ∈ range (size N), (edge a N j - 1)

/- 用单位根正交性求和，再由零位移的自相关等式减去常数项。 -/
private lemma total_eq {a : ℤ → ℂ} (ha : Corr a) {N : ℕ} (hN : 0 < N) :
    total a N = ∑' n : ℤ, K N n * ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
  have h₁ : HasSum (fun n : ℤ => (size N : ℂ) * ((weight N n : ℂ)^2 * root N ^ n) *
      ((‖a n‖ ^ 2 : ℝ) : ℂ)) (∑ j ∈ range (size N), edge a N j) := by
    rw [edge_sum a hN]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp [weight_zero hn]
  have h₂ : HasSum (fun n : ℤ => ((‖a n‖ ^ 2 : ℝ) : ℂ)) 1 := by
    simpa only [add_zero, Complex.mul_conj, normSq_eq_norm_sq, if_true] using ha 0
  have h := h₁.sub (h₂.mul_left (size N : ℂ))
  rw [total, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  symm
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro n
  unfold K
  ring

private lemma total_limit {a : ℤ → ℂ} (ha : Corr a)
    (h₁ : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2)) {s : ℝ}
    (hs : HasSum (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) s) :
    Tendsto (total a) atTop (𝓝 ((s : ℂ) * (2 * π * I))) := by
  have hsum : HasSum (fun n : ℤ => phase n * ((‖a n‖ ^ 2 : ℝ) : ℂ))
      ((s : ℂ) * (2 * π * I)) := by
    apply ((ofRealCLM.hasSum hs).mul_right (2 * π * I)).congr_fun
    intro n
    simp only [ofRealCLM_apply, ofReal_mul, ofReal_intCast, phase]
    ring
  rw [← hsum.tsum_eq]
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun N n => K N n * ((‖a n‖ ^ 2 : ℝ) : ℂ))
    (h₁.mul_left (520 + 2 * ‖(2 * π * I : ℂ)‖))
    (fun n => (K_limit n).mul_const _) ?_).congr' ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    intro n
    rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (K_bound hN n) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact (total_eq ha hN).symm

private def err (a : ℤ → ℂ) (N : ℕ) :=
  ∑ j ∈ range (size N), ‖edge a N j - 1‖ ^ 2

/- 对单位圆盘内的 z，有 ‖z - 1‖² ≤ 2(1 - Re z)。极限为纯虚数，
所以实部同时控制所有取样乘积到 1 的距离与对数的总余项。 -/
private lemma err_le {a : ℤ → ℂ} (ha : Corr a) {N : ℕ} (hN : 0 < N) :
    err a N ≤ -2 * (total a N).re := by
  rw [total, re_sum, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have h : ‖edge a N j‖ ≤ 1 := by
    rw [edge, norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (sample_le ha hN _) (norm_nonneg _) (sample_le ha hN _)
  rw [Complex.sq_norm, normSq_sub, normSq_eq_norm_sq, normSq_one, map_one, mul_one,
    sub_re, one_re]
  nlinarith [norm_nonneg (edge a N j)]

private lemma log_bound {z : ℂ} (hz : ‖z - 1‖ < 1 / 2) :
    ‖log z - (z - 1)‖ ≤ ‖z - 1‖ ^ 2 := by
  have h := norm_log_one_add_sub_self_le (show ‖z - 1‖ < 1 by linarith)
  rw [show 1 + (z - 1) = z by ring] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), ← div_eq_mul_inv,
    div_le_iff₀ (by linarith : 0 < 1 - ‖z - 1‖)]
  nlinarith [mul_nonneg (sq_nonneg ‖z - 1‖) (show 0 ≤ 1 / 2 - ‖z - 1‖ by linarith)]

private def logSum (a : ℤ → ℂ) (N : ℕ) := ∑ j ∈ range (size N), log (edge a N j)

private lemma small_edge {a : ℤ → ℂ} {N : ℕ} (he : err a N < 1 / 4)
    {j : ℕ} (hj : j ∈ range (size N)) : ‖edge a N j - 1‖ < 1 / 2 := by
  have h : ‖edge a N j - 1‖ ^ 2 ≤ err a N :=
    single_le_sum (f := fun i => ‖edge a N i - 1‖ ^ 2) (fun _ _ => sq_nonneg _) hj
  nlinarith

private lemma edge_ne {a : ℤ → ℂ} {N : ℕ} (he : err a N < 1 / 4)
    {j : ℕ} (hj : j ∈ range (size N)) : edge a N j ≠ 0 := by
  intro hz
  have h := small_edge he hj
  rw [hz, zero_sub, norm_neg, norm_one] at h
  norm_num at h

private lemma logSum_bound {a : ℤ → ℂ} {N : ℕ} (he : err a N < 1 / 4) :
    ‖logSum a N - total a N‖ ≤ err a N := by
  rw [logSum, total, ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ hj => log_bound (small_edge he hj))

private lemma turn_eq (a : ℤ → ℂ) (N : ℕ) : turn a N = (logSum a N).im := by
  rw [logSum, im_sum]
  rfl

/- 取样首尾相接，所有相邻乘积之积等于所有取样值之积的模平方。
由复指数公式，总转角的余弦等于 1。 -/
private lemma turn_cos {a : ℤ → ℂ} {N : ℕ} (hN : 0 < N) (he : err a N < 1 / 4) :
    Real.cos (turn a N) = 1 := by
  have h0 : sample a N 0 ≠ 0 := by
    intro h
    have hpos : 0 < size N := by unfold size; positivity
    apply edge_ne he (mem_range.mpr hpos)
    simp [edge, h]
  have hp : (∏ j ∈ range (size N), sample a N (j+1)) =
      ∏ j ∈ range (size N), sample a N j := by
    apply mul_right_cancel₀ h0
    rw [← prod_range_succ', prod_range_succ, periodic a hN]
  have hprod : exp (logSum a N) =
      ↑(normSq (∏ j ∈ range (size N), sample a N j)) := by
    rw [logSum, exp_sum, prod_congr rfl (fun j hj => exp_log (edge_ne he hj))]
    simp only [edge, prod_mul_distrib, hp, ← map_prod, Complex.mul_conj]
  have hreal : (exp (logSum a N)).re = ‖exp (logSum a N)‖ := by
    rw [hprod, ofReal_re, Complex.norm_of_nonneg (normSq_nonneg _)]
  rw [exp_re, norm_exp] at hreal
  rw [turn_eq]
  exact mul_left_cancel₀ (Real.exp_pos (logSum a N).re).ne' (by rwa [mul_one])

private lemma discrete_limit {u : ℕ → ℝ} {s : ℝ} (hu : Tendsto u atTop (𝓝 s))
    (hc : ∀ᶠ N in atTop, Real.cos (u N) = 1) :
    ∃ m : ℤ, (m : ℝ) * (2 * π) = s ∧ ∀ᶠ N in atTop, u N = s := by
  have ht : Tendsto (fun N => Real.cos (u N)) atTop (𝓝 (Real.cos s)) :=
    (Real.continuous_cos.tendsto s).comp hu
  have hs : Real.cos s = 1 := tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds hc
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff s).mp hs
  refine ⟨m, hm, ?_⟩
  have hp : 0 < 2 * π := by positivity
  filter_upwards [hc, Metric.tendsto_nhds.mp hu (2 * π) hp] with N hN hd
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (u N)).mp hN
  rw [Real.dist_eq, ← hk, ← hm, ← sub_mul, abs_mul, abs_of_pos hp] at hd
  have hlt : |(k : ℝ) - m| < 1 := (mul_lt_mul_iff_left₀ hp).mp (by rwa [one_mul])
  have he : |k - m| < (1 : ℤ) := by exact_mod_cast hlt
  rw [abs_lt] at he
  have hkm : k = m := by omega
  rw [← hk, ← hm, hkm]

private lemma finish {a : ℤ → ℂ} (ha : Corr a) {s : ℝ}
    (ht : Tendsto (total a) atTop (𝓝 ((s : ℂ) * (2 * π * I)))) :
    ∃ m : ℤ, (m : ℝ) = s ∧ ∀ᶠ N in atTop, (∀ j < size N, ‖edge a N j - 1‖ < 1 / 2) ∧
      turn a N = 2 * π * (m : ℝ) := by
  have hr : Tendsto (fun N => (total a N).re) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp ht
  have hlim : Tendsto (err a) atTop (𝓝 0) := by
    have hub := hr.const_mul (-2)
    rw [mul_zero] at hub
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    · exact Eventually.of_forall fun _ => sum_nonneg fun _ _ => sq_nonneg _
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact err_le ha hN
  have he := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  have hd : Tendsto (fun N => logSum a N - total a N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => norm_nonneg _)
    exact he.mono fun _ h => logSum_bound h
  have hl : Tendsto (logSum a) atTop (𝓝 ((s : ℂ) * (2 * π * I))) := by
    simpa only [sub_add_cancel, zero_add] using hd.add ht
  have hu : Tendsto (turn a) atTop (𝓝 (s * (2 * π))) := by
    simpa [Function.comp_def, ← turn_eq] using (Complex.continuous_im.tendsto _).comp hl
  have hc : ∀ᶠ N in atTop, Real.cos (turn a N) = 1 := by
    filter_upwards [he, eventually_gt_atTop 0] with N h hN
    exact turn_cos hN h
  obtain ⟨m, hm, hfin⟩ := discrete_limit hu hc
  have hms : (m : ℝ) = s := mul_right_cancel₀ (by positivity : 2 * π ≠ 0) hm
  refine ⟨m, hms, ?_⟩
  filter_upwards [he, hfin] with N h hN
  refine ⟨?_, by rw [hN, hms, mul_comm]⟩
  exact fun _ hj => small_edge h (mem_range.mpr hj)

end DiscreteTurn

open DiscreteTurn in
theorem OMA.solution : type_of% @OMA.S_mo_255343_c2.main := by
  intro a h₁ ha
  have hs : Summable (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm] using h₁
  obtain ⟨m, hm, hturn⟩ := finish ha (total_limit ha h₁ hs.hasSum)
  exact ⟨m, hm.symm ▸ hs.hasSum, hturn⟩

end

