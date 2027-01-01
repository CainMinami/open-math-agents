import OMAStatements.S_mo_35445_c2

open OMA.S_mo_35445_c2 Matrix Polynomial Finset

namespace HessenbergEstimate
noncomputable section

/- 先用分裂多项式的乘法归纳，证明幂迹公式。
这个论证允许重根和非平凡 Jordan 块。 -/

private theorem det_eval_eq {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (D : Matrix κ κ ℂ)
    (hc : A.charpoly = D.charpoly) (p : ℂ[X]) :
    (aeval A p).det = (aeval D p).det := by
  have hd : Fintype.card ι = Fintype.card κ := by
    rw [← A.charpoly_natDegree_eq_dim, hc, D.charpoly_natDegree_eq_dim]
  have hp := IsAlgClosed.splits p
  induction hp using Submonoid.closure_induction with
  | mem f hf =>
    obtain (⟨r, rfl⟩ | ⟨r, rfl⟩) := hf
    · simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def, hd]
    · have h := congrArg (Polynomial.eval (-r)) hc
      rw [Matrix.eval_charpoly, Matrix.eval_charpoly, map_neg, map_neg,
        neg_sub_left, neg_sub_left, Matrix.det_neg, Matrix.det_neg, hd] at h
      rw [map_add, map_add, aeval_X, aeval_X, aeval_C, aeval_C]
      exact mul_left_cancel₀ (by simp : (-1 : ℂ) ^ Fintype.card κ ≠ 0) h
  | one => simp
  | mul f g _ _ hf hg => rw [map_mul, map_mul, det_mul, det_mul, hf, hg]

private theorem moments {n : ℕ} (A : Mat n) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → ℂ), Fintype.card ι = n ∧
      Set.range v = spectrum ℂ A ∧ ∀ k : ℕ, (A ^ k).trace = ∑ i, v i ^ k := by
  classical
  let m := A.charpoly.roots
  let v : m → ℂ := fun i => (i : ℂ)
  refine ⟨m, inferInstance, v, ?_, ?_, ?_⟩
  · rw [Multiset.card_coe, ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      A.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots A.charpoly_monic.ne_zero]
    change (∃ i : m, (i : ℂ) = z) ↔ z ∈ m
    simp
    constructor
    · rintro ⟨i⟩
      exact Multiset.count_pos.mp (Nat.zero_lt_of_lt i.isLt)
    · intro h
      exact ⟨⟨0, Multiset.count_pos.mpr h⟩⟩
  · let D := Matrix.diagonal v
    have hc : A.charpoly = D.charpoly := by
      rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic,
        Matrix.charpoly_diagonal]
      change (m.map (fun z => X - C z)).prod =
        (univ.val.map fun i : m => X - C (i : ℂ)).prod
      rw [Multiset.map_univ m (fun z => X - C z)]
    intro k
    have hpow : (A ^ k).charpoly = (D ^ k).charpoly := by
      apply Polynomial.funext
      intro z
      rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
      have h := det_eval_eq A D hc (C z - X ^ k)
      rw [map_sub, map_sub, aeval_C, aeval_C, aeval_X_pow, aeval_X_pow] at h
      exact h
    rw [Matrix.trace_eq_sum_roots_charpoly, hpow, ← Matrix.trace_eq_sum_roots_charpoly]
    simp [D, Matrix.diagonal_pow]

private theorem center_spectrum {n : ℕ} (Q H : RealMat n) (hq : Q.transpose * Q = 1) :
    spectrum ℂ (center (Q * H * Q.transpose)) = spectrum ℂ (center H) := by
  have hr : Q * Q.transpose = 1 := mul_eq_one_comm.mp hq
  have h : center (Q * H * Q.transpose) =
      Complex.ofRealHom.mapMatrix Q * center H * Complex.ofRealHom.mapMatrix Q.transpose := by
    unfold center
    rw [Matrix.trace_mul_cycle, hq, one_mul, ← map_mul, ← map_mul,
      mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hr]
  ext z
  rw [h, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_mul_comm, ← mul_assoc, ← map_mul, hq, map_one, one_mul]

private theorem center_hess {n : ℕ} (H : RealMat n) (hh : upperHessenberg H) :
    upperHessenberg (center H) := by
  intro i j hij
  have hne : i ≠ j := by intro e; subst j; omega
  simp [center, RingHom.mapMatrix_apply, hne, hh i j hij]

private theorem center_trace {n : ℕ} (hn : 0 < n) (H : RealMat n) : (center H).trace = 0 := by
  have h : (n : ℝ) ≠ 0 := by positivity
  rw [center, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ h,
    sub_self, map_zero]

private theorem squares_spec {n : ℕ} (X : Mat n) (j : ℕ) :
    (squares X j).value = X ^ (2 ^ j) ∧ (squares X j).work = j * squareCost n := by
  induction j with
  | zero => simp [squares]
  | succ j ih =>
    simp only [squares, multiply, ih.1, ih.2, Nat.cast_succ, add_mul, one_mul]
    rw [pow_succ 2, pow_mul, pow_two]
    simp

private theorem table_spec {n : ℕ} (X : Mat n) (j : ℕ) :
    (∀ i ≤ j, (table X j).value i = X ^ i) ∧ (table X j).work = j * squareCost n := by
  induction j with
  | zero => simp [table]
  | succ j ih =>
    constructor
    · intro i hi
      simp only [table, multiply]
      split
      · exact ih.1 i (by omega)
      · rw [ih.1 j le_rfl, show i = j + 1 by omega, pow_succ]
    · simp [table, multiply, ih.2, add_mul]

private theorem width_sq (n : ℕ) : 4 * n ≤ width n * width n := by
  unfold width
  have h := Nat.lt_succ_sqrt n
  simp only [Nat.succ_eq_add_one] at h
  nlinarith

private theorem dim_le (n : ℕ) : n ≤ (width n)^2 := by
  rw [pow_two]
  have := width_sq n
  omega

private theorem fits (n : ℕ) : n * n ≤ (width n)^3 * width n := by
  rw [← pow_succ, ← pow_two]
  have h := Nat.pow_le_pow_left (dim_le n) 2
  rwa [← pow_mul] at h

/- 补零只改变内维，不改变点积。 -/
private theorem packed_dot {n s : ℕ} (h : n * n ≤ s^3 * s) (X Y : Mat n) :
    (∑ b : Fin (s^3), ∑ u : Fin s, packed X (finProdFinEquiv (b,u)) *
      packed Y.transpose (finProdFinEquiv (b,u))) = (X * Y).trace := by
  let f (t : Fin (s^3 * s)) := packed X t * packed Y.transpose t
  let e : Fin n × Fin n → Fin (s^3 * s) := fun p => Fin.castLE h (finProdFinEquiv p)
  have he : Function.Injective e := (Fin.castLE_injective h).comp finProdFinEquiv.injective
  calc
    _ = ∑ t : Fin (s^3 * s), f t := by
      rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]
    _ = ∑ p : Fin n × Fin n, X p.1 p.2 * Y p.2 p.1 := by
      symm
      refine Fintype.sum_of_injective e he _ _ ?_ ?_
      · intro t ht
        have hout : ¬t.val < n * n := by
          intro hin
          apply ht
          refine ⟨finProdFinEquiv.symm ⟨t.val, hin⟩, ?_⟩
          unfold e
          rw [Equiv.apply_symm_apply]
          rfl
        simp [f, packed, hout]
      · intro p
        have hp : (e p).val < n * n := (finProdFinEquiv p).isLt
        have hid : finProdFinEquiv.symm (⟨(e p).val, hp⟩ : Fin (n*n)) = p :=
          finProdFinEquiv.symm_apply_apply p
        simp only [f, packed, dif_pos hp, hid, Matrix.transpose_apply]
    _ = _ := by simp [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply]

private theorem batch_spec {n s : ℕ} (h : n * n ≤ s^3 * s) (B : Mat n) (i j : Fin s) :
    (batch s (table B s).value (table ((table B s).value s) s).value).value i j =
      (B ^ (i.val + s * j.val + 1)).trace := by
  rw [(table_spec B s).1 s le_rfl]
  simp only [batch, blockProduct, multiply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
    (table_spec B s).1 (i.val + 1) i.isLt, (table_spec (B ^ s) s).1 j.val j.isLt.le]
  rw [show i.val + s * j.val + 1 = i.val + 1 + s * j.val by omega,
    pow_add B (i.val + 1) (s * j.val), pow_mul B s j.val]
  exact packed_dot h _ _

private theorem value_spec {n : ℕ} (H : RealMat n) :
    (estimate H).value =
      (univ : Finset (Fin (width n) × Fin (width n))).sup'
        ⟨(⟨0, by unfold width; omega⟩, ⟨0, by unfold width; omega⟩), mem_univ _⟩
        (fun p => ‖(center H ^ powerIndex p).trace‖ ^ (1 / (powerIndex p : ℝ))) := by
  simp only [estimate, finish, (squares_spec (center H) 12).1]
  rw [(table_spec (center H ^ (2 ^ 12)) (width n)).1 _ le_rfl]
  apply Finset.sup'_congr _ rfl
  intro p _
  rw [batch_spec (fits n), ← pow_mul (center H) (2 ^ 12) (width n), ← pow_mul,
    show (2 : ℕ)^12 = 4096 by norm_num]
  rfl

/- Fejér 核的有限和。将相位固定在一个最大模特征值上，
其贡献为 N²，其余每一项在闭单位圆盘中均非负。 -/

private def seriesPart (z : ℂ) (k : ℕ) : ℂ := ∑ j ∈ range k, z ^ j

private def kernelSum (z : ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, (2 * (seriesPart z (k+1)).re - 1)

private theorem kernel_pos {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) : 0 ≤ kernelSum z N := by
  suffices h : ‖seriesPart z N‖ ^ 2 ≤ kernelSum z N from (sq_nonneg _).trans h
  induction N with
  | zero => simp [seriesPart, kernelSum]
  | succ k ih =>
    have recEq : seriesPart z (k+1) = 1 + z * seriesPart z k := by
      unfold seriesPart
      rw [sum_range_succ', Finset.mul_sum]
      simp only [pow_succ', pow_zero, add_comm]
    have hmul : ‖z * seriesPart z k‖ ≤ ‖seriesPart z k‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hz
    have hb := (pow_le_pow_left₀ (norm_nonneg _) hmul 2).trans ih
    unfold kernelSum at ih hb ⊢
    rw [sum_range_succ, recEq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    simp only [norm_one, one_mul, Complex.conj_re, Complex.add_re,
      Complex.one_re, Complex.normSq_eq_norm_sq]
    linarith

private theorem kernel_one (N : ℕ) : kernelSum 1 N = (N : ℝ) ^ 2 := by
  induction N with
  | zero => simp [kernelSum]
  | succ k ih =>
    unfold kernelSum at *
    rw [sum_range_succ, ih]
    simp [seriesPart]
    ring

private theorem large_moment {ι : Type} [Fintype ι] (v : ι → ℂ) (a : ι)
    (ha : v a = 1) (hv : ∀ i, ‖v i‖ ≤ 1) (N : ℕ) (hN : 0 < N)
    (hcard : 4 * Fintype.card ι ≤ N) :
    ∃ j < N, 1 / (4 * (N : ℝ)) ≤ ‖∑ i, (v i) ^ (j+1)‖ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 4 * (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hcard
  have low : (N : ℝ)^2 ≤ ∑ i, kernelSum (v i) N := by
    rw [← kernel_one, ← ha]
    exact single_le_sum (f := fun i => kernelSum (v i) N)
      (fun i _ => kernel_pos (hv i) _) (mem_univ a)
  by_contra! h
  have step (k : ℕ) (hk : k ∈ range N) :
      (∑ i, (2 * (seriesPart (v i) (k+1)).re - 1)) ≤ (N : ℝ) / 2 := by
    have e : (∑ i, (seriesPart (v i) (k+1)).re) =
        (Fintype.card ι : ℝ) + ∑ j ∈ range k, (∑ i, (v i) ^ (j+1)).re := by
      simp only [seriesPart, sum_range_succ', pow_zero, Complex.add_re,
        Complex.one_re, Complex.re_sum, sum_add_distrib, sum_const, card_univ,
        nsmul_eq_mul, mul_one]
      rw [sum_comm, add_comm]
    have ub : (∑ j ∈ range k, (∑ i, (v i) ^ (j+1)).re) ≤ 1 / 4 := by
      calc
        _ ≤ ∑ _j ∈ range k, 1 / (4 * (N : ℝ)) := by
          apply sum_le_sum
          intro j hj
          exact (Complex.re_le_norm _).trans
            (h j ((mem_range.mp hj).trans (mem_range.mp hk))).le
        _ = (k : ℝ) / (4 * N) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hkn : (k : ℝ) < N := by exact_mod_cast mem_range.mp hk
          linarith
    have h4 : (4 : ℝ) ≤ N := by
      have : (1 : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
      linarith
    rw [sum_sub_distrib, ← Finset.mul_sum, e, sum_const, card_univ, nsmul_eq_mul]
    linarith
  unfold kernelSum at low
  rw [sum_comm] at low
  have upper := sum_le_sum step
  rw [sum_const, card_range, nsmul_eq_mul] at upper
  nlinarith

/- 固定误差放大因子。Bernoulli 不等式给出对整个下标区间一致的界。 -/

private def factor : ℝ := 1001 / 1000

private theorem factor_pos : 0 < factor := by norm_num [factor]

private theorem amplification (s j : ℕ) :
    4 * ((s * s : ℕ) : ℝ) ≤ factor ^ (4096 * s * (j+1)) := by
  have h : 2 * (s : ℝ) ≤ factor ^ (2048 * s) := by
    have ht := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 1000 by norm_num) (2048 * s)
    rw [show (1 : ℝ) + 1 / 1000 = factor by norm_num [factor]] at ht
    push_cast at ht
    linarith
  calc
    _ = (2 * (s : ℝ)) ^ 2 := by push_cast; ring
    _ ≤ (factor ^ (2048 * s)) ^ 2 := pow_le_pow_left₀ (by positivity) h _
    _ = factor ^ (4096 * s) := by rw [← pow_mul, show 2048 * s * 2 = 4096 * s by omega]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num [factor]) (by rw [Nat.mul_succ]; omega)

private def sample {n : ℕ} (A : Mat n) (k : ℕ) : ℝ :=
  ‖(A ^ k).trace‖ ^ (1 / (k : ℝ))

private theorem sample_nonneg {n : ℕ} (A : Mat n) (k : ℕ) : 0 ≤ sample A k :=
  Real.rpow_nonneg (norm_nonneg _) _

private theorem sample_pow {n : ℕ} (A : Mat n) {k : ℕ} (hk : 0 < k) :
    sample A k ^ k = ‖(A ^ k).trace‖ := by
  rw [sample, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hk.ne']

private theorem sample_upper {n : ℕ} {ι : Type} [Fintype ι] (A : Mat n)
    (v : ι → ℂ) (hc : Fintype.card ι = n)
    (hm : ∀ k : ℕ, (A ^ k).trace = ∑ i, v i ^ k)
    (a : ι) (ha : ∀ i, ‖v i‖ ≤ ‖v a‖) (j : ℕ) :
    sample A (4096 * width n * (j+1)) ≤ factor * ‖v a‖ := by
  let k := 4096 * width n * (j+1)
  have hk : 0 < k := by unfold k width; positivity
  have hn : (Fintype.card ι : ℝ) ≤ factor ^ k := by
    apply le_trans _ (amplification (width n) j)
    rw [hc]
    exact_mod_cast (show n ≤ 4 * (width n * width n) by have := width_sq n; omega)
  apply le_of_pow_le_pow_left₀ hk.ne' (mul_nonneg factor_pos.le (norm_nonneg _))
  rw [sample_pow A hk, hm, mul_pow]
  calc
    _ ≤ ∑ i, ‖v i ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖v a‖ ^ k := sum_le_sum fun i _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ha i) _
    _ = (Fintype.card ι : ℝ) * ‖v a‖ ^ k := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg (v a)) k)

private theorem sample_lower {n : ℕ} {ι : Type} [Fintype ι] (A : Mat n)
    (v : ι → ℂ) (hc : Fintype.card ι = n)
    (hm : ∀ k : ℕ, (A ^ k).trace = ∑ i, v i ^ k)
    (a : ι) (ha : ∀ i, ‖v i‖ ≤ ‖v a‖) :
    ∃ j < width n * width n, ‖v a‖ ≤ factor * sample A (4096 * width n * (j+1)) := by
  let s := width n
  have hs : 0 < s := by unfold s width; omega
  have hN := Nat.mul_pos hs hs
  by_cases hzero : v a = 0
  · refine ⟨0, hN, ?_⟩
    rw [hzero, norm_zero]
    exact mul_nonneg factor_pos.le (sample_nonneg _ _)
  have hr := norm_pos_iff.mpr hzero
  let u : ι → ℂ := fun i => (v i / v a) ^ (4096 * s)
  have hu (i : ι) : ‖u i‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_pow, norm_div]
    exact pow_le_one₀ (by positivity) ((div_le_one hr).mpr (ha i))
  obtain ⟨j, hj, hj'⟩ := large_moment u a (by simp [u, hzero]) hu (s*s) hN
    (by rw [hc]; exact width_sq n)
  refine ⟨j, hj, ?_⟩
  let k := 4096 * s * (j+1)
  have hk : 0 < k := by unfold k; positivity
  have he : (∑ i, (u i) ^ (j+1)) = (A ^ k).trace / (v a) ^ k := by
    rw [hm, Finset.sum_div]
    exact sum_congr rfl fun i _ => by rw [show u i = (v i / v a) ^ (4096 * s) by rfl,
      ← pow_mul, div_pow]
  rw [he, norm_div, norm_pow] at hj'
  have ht := (div_le_div_iff₀ (by positivity) (pow_pos hr k)).mp hj'
  change ‖v a‖ ≤ factor * sample A k
  apply le_of_pow_le_pow_left₀ hk.ne' (mul_nonneg factor_pos.le (sample_nonneg _ _))
  rw [mul_pow, sample_pow A hk]
  rw [one_mul, mul_comm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (amplification s j) (norm_nonneg _))

private theorem accuracy {n : ℕ} (hn : 0 < n) (H : RealMat n) :
    ∃ r : ℝ, IsGreatest (norm '' spectrum ℂ (center H)) r ∧
      |(estimate H).value - r| ≤ r / 1000 := by
  obtain ⟨ι, inst, v, hc, hv, hm⟩ := moments (center H)
  have : Nonempty ι := Fintype.card_pos_iff.mp (hc.symm ▸ hn)
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun i => ‖v i‖) univ_nonempty
  have hmax : ∀ i, ‖v i‖ ≤ ‖v a‖ := fun i => ha i (mem_univ _)
  refine ⟨‖v a‖, ?_, ?_⟩
  · rw [← hv]
    refine ⟨⟨v a, ⟨a, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hmax i
  have upper : (estimate H).value ≤ factor * ‖v a‖ := by
    rw [value_spec]
    apply Finset.sup'_le
    intro p _
    exact sample_upper (center H) v hc hm a hmax (p.1.val + width n * p.2.val)
  have lower : ‖v a‖ ≤ factor * (estimate H).value := by
    obtain ⟨j, hj, h⟩ := sample_lower (center H) v hc hm a hmax
    refine h.trans (mul_le_mul_of_nonneg_left ?_ factor_pos.le)
    have hs : 0 < width n := by unfold width; omega
    let p : Fin (width n) × Fin (width n) :=
      (⟨j % width n, Nat.mod_lt j hs⟩, ⟨j / width n, (Nat.div_lt_iff_lt_mul hs).mpr hj⟩)
    have he : powerIndex p = 4096 * width n * (j+1) := by
      simp only [powerIndex, p, Nat.mod_add_div]
    rw [value_spec, ← he]
    exact Finset.le_sup' (fun q => sample (center H) (powerIndex q)) (mem_univ p)
  unfold factor at lower upper
  rw [abs_le]
  constructor <;> linarith [norm_nonneg (v a)]

/- 计算图的计费。三个幂表各做 s 次矩阵乘法，
矩形乘法的内维可分成至多 s³ 块。 -/

private theorem work_formula {n : ℕ} (H : RealMat n) :
    (estimate H).work =
    4 * (n : ℝ)^2 + 12 * squareCost n + 3 * (width n : ℝ) * squareCost n +
    (width n : ℝ)^3 * (squareCost (width n) + (width n : ℝ)^2) +
    10 * (width n : ℝ)^2 := by
  simp only [estimate, batch, blockProduct, multiply, (squares_spec _ _).2, (table_spec _ _).2,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem work_bound_aux (x y : ℝ) (hx : 0 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y^2) :
    4 * x^2 + 12 * x^(12/5 : ℝ) + 3 * y * x^(12/5 : ℝ) +
    y^3 * (y^(12/5 : ℝ) + y^2) + 10 * y^2 ≤ 31 * y^(29/5 : ℝ) := by
  have hy' : 0 < y := by linarith
  have hsmall (a : ℝ) (ha : a ≤ 29/5) : y^a ≤ y^(29/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy ha
  have h1 : x^2 ≤ y^(29/5 : ℝ) := by
    calc
      _ ≤ (y^2)^2 := pow_le_pow_left₀ hx hxy _
      _ = y^(4 : ℝ) := by norm_num [← pow_mul]
      _ ≤ _ := hsmall _ (by norm_num)
  have h2 : x^(12/5 : ℝ) ≤ y^(24/5 : ℝ) := by
    calc
      _ ≤ (y^2)^(12/5 : ℝ) := Real.rpow_le_rpow hx hxy (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul hy'.le]; norm_num
  have h3 : y * x^(12/5 : ℝ) ≤ y^(29/5 : ℝ) := by
    calc
      _ ≤ y * y^(24/5 : ℝ) := mul_le_mul_of_nonneg_left h2 hy'.le
      _ = y^(29/5 : ℝ) := by
        rw [show (29/5 : ℝ) = 1 + 24/5 by norm_num, Real.rpow_add hy', Real.rpow_one]
  have h4 : y^3 * y^(12/5 : ℝ) ≤ y^(29/5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hy']
    exact hsmall _ (by norm_num)
  have h5 : y^3 * y^2 ≤ y^(29/5 : ℝ) := by
    rw [← pow_add, ← Real.rpow_natCast]
    exact hsmall _ (by norm_num)
  have h6 : y^2 ≤ y^(29/5 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact hsmall _ (by norm_num)
  linarith only [h1, h2.trans (hsmall _ (by norm_num)), h3, h4, h5, h6]

private theorem work_bound {n : ℕ} (hn : 0 < n) (H : RealMat n) :
    (estimate H).work ≤ (31 * (4 : ℝ)^(29/5 : ℝ)) * (n : ℝ)^(29/10 : ℝ) := by
  have hs : 1 ≤ (width n : ℝ) := by
    exact_mod_cast (show 1 ≤ width n by unfold width; omega)
  have hx : (n : ℝ) ≤ (width n : ℝ)^2 := by exact_mod_cast dim_le n
  have hw : (width n : ℝ) ≤ 4 * Real.sqrt n := by
    have ht : (Nat.sqrt n : ℝ)^2 ≤ (n : ℝ) := by
      rw [pow_two]
      exact_mod_cast Nat.sqrt_le n
    have hu : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr ht
    have hv : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
      exact_mod_cast hn
    unfold width
    push_cast
    linarith
  rw [work_formula]
  apply le_trans (work_bound_aux _ _ (by positivity) hs hx)
  calc
    _ ≤ 31 * (4 * Real.sqrt n) ^ (29/5 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hw (by norm_num)) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity), ← mul_assoc]
      norm_num

end
end HessenbergEstimate

open HessenbergEstimate

theorem OMA.solution : type_of% @OMA.S_mo_35445_c2.main := by
  refine ⟨31 * (4 : ℝ)^(29/5 : ℝ), by positivity, ?_⟩
  intro n hn A Q H hq hA hh
  subst A
  refine ⟨center_hess H hh, center_trace hn H, ?_, work_bound hn H, ?_⟩
  · have h := Nat.pow_le_pow_left (dim_le n) 2
    rwa [← pow_mul] at h
  · obtain ⟨r, hr, he⟩ := accuracy hn H
    exact ⟨r, hr, by rw [center_spectrum Q H hq]; exact hr, he⟩

