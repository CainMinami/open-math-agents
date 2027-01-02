import OMAStatements.S_oeis_a185095_c2

open OMA.S_oeis_a185095_c2

namespace A185095
noncomputable section

open PowerSeries Finset

/- m 表示顶点数。D (2*q) 正是第 q 行的分母。 -/
def D (m : ℕ) : PowerSeries ℝ :=
  mk fun r => (-1 : ℝ)^r * (m-r).choose r

lemma coeff_D (m r : ℕ) : coeff r (D m) = (-1 : ℝ)^r * (m-r).choose r :=
  coeff_mk _ _

@[simp] lemma const_D (m : ℕ) : constantCoeff (D m) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_D]
  simp

lemma small_D {m : ℕ} (h : m ≤ 1) : D m = 1 := by
  ext r
  rw [coeff_D, coeff_one]
  cases r with
  | zero => simp
  | succ r => simp [Nat.choose_eq_zero_of_lt (show m - (r+1) < r+1 by omega)]

lemma step_D (m : ℕ) : D (m+2) = D (m+1) - X * D m := by
  ext r
  cases r with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ r =>
    rw [map_sub, coeff_succ_X_mul, coeff_D, coeff_D, coeff_D,
        show m+1-(r+1) = m-r by omega]
    by_cases h : r ≤ m
    · rw [show m+2-(r+1) = m-r+1 by omega, Nat.choose_succ_succ, pow_succ]
      push_cast
      ring
    · simp [Nat.choose_eq_zero_of_lt (show m+1-r < r+1 by omega),
        Nat.choose_eq_zero_of_lt (show m-r < r+1 by omega),
        Nat.choose_eq_zero_of_lt (show m-r < r by omega)]

lemma den (q : ℕ) : ∑ r ∈ range (q+1), term q r = D (2*q) := by
  ext n
  rw [map_sum, coeff_D, sum_eq_single n]
  · simp only [term, coeff_C_mul_X_pow, if_true]
  · intro r _ hr
    simp only [term, coeff_C_mul_X_pow, if_neg (Ne.symm hr)]
  · intro hn
    rw [mem_range] at hn
    simp [term, Nat.choose_eq_zero_of_lt (show 2*q-n < n by omega)]

/- E 将第 n 项系数乘以 n。L 是形式对数导数乘以 X。 -/
def E (f : PowerSeries ℝ) := X * derivative ℝ f
def L (f : PowerSeries ℝ) := E f * f⁻¹

lemma coeff_E (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (E f) = n * coeff n f := by
  cases n with
  | zero => simp [E]
  | succ n =>
    rw [E, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

lemma num (q : ℕ) : (∑ r ∈ range q, C ((q-r:ℕ):ℝ) * term q r) =
    (q : PowerSeries ℝ) * D (2*q) - E (D (2*q)) := by
  ext n
  rw [map_sum, map_sub, coeff_E, ← map_natCast (C (R := ℝ)) q,
    coeff_C_mul, coeff_D, sum_eq_single n]
  · rw [coeff_C_mul, term, coeff_C_mul_X_pow, if_pos rfl]
    by_cases h : n ≤ q
    · rw [Nat.cast_sub h]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show 2*q-n < n by omega)]
  · intro r _ hr
    rw [coeff_C_mul, term, coeff_C_mul_X_pow, if_neg (Ne.symm hr), mul_zero]
  · intro hn
    rw [mem_range] at hn
    simp [Nat.sub_eq_zero_of_le (by omega : q ≤ n)]

lemma row_eq (q : ℕ) : row q = q - L (D (2*q)) := by
  unfold row
  rw [den, num, sub_mul, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  rfl

lemma L_mul {f g : PowerSeries ℝ} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) : L (f*g) = L f + L g := by
  have af := PowerSeries.mul_inv_cancel f (by simp [hf])
  have ag := PowerSeries.mul_inv_cancel g (by simp [hg])
  unfold L E
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.mul_inv_rev]
  linear_combination (X * derivative ℝ g * g⁻¹) * af + (X * derivative ℝ f * f⁻¹) * ag

lemma L_congr {f g : PowerSeries ℝ} {n : ℕ} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (h : X^n ∣ f - g) : X^n ∣ L f - L g := by
  have he : X^n ∣ E f - E g := by
    rw [X_pow_dvd_iff] at h ⊢
    intro i hi
    rw [map_sub, coeff_E, coeff_E, ← mul_sub, ← map_sub, h i hi, mul_zero]
  have af := PowerSeries.mul_inv_cancel f (by simp [hf])
  have ag := PowerSeries.mul_inv_cancel g (by simp [hg])
  have eq : L f - L g = (E f - E g) * f⁻¹ - (f-g) * (E g * f⁻¹ * g⁻¹) := by
    unfold L
    linear_combination (E g * g⁻¹) * af - (E g * f⁻¹) * ag
  rw [eq]
  exact dvd_sub (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left h _)


/- 间隔为二的行列式恒等式使列的二阶差分最终消失。 -/
lemma cassini (m : ℕ) :
    D (m+2) * D (m+2) - D m * D (m+4) = X^(m+1) := by
  induction m with
  | zero =>
    rw [step_D 2, step_D 1, step_D 0, small_D (m := 0) (by decide),
      small_D (m := 1) (by decide)]
    ring
  | succ m ih =>
    rw [pow_succ, ← ih]
    change D (m+3) * D (m+3) - D (m+1) * D (m+5) = _
    rw [step_D (m+3), step_D (m+2), step_D (m+1), step_D m]
    ring

lemma row_diff (q k : ℕ) (hk : k ≤ 2*q) :
    R (q+2) k - R (q+1) k - (R (q+1) k - R q k) = 0 := by
  have h := L_congr (f := D (2*q+2) * D (2*q+2)) (g := D (2*q) * D (2*q+4))
    (n := 2*q+1) (by simp) (by simp) (dvd_of_eq (cassini (2*q)).symm)
  rw [L_mul (const_D _) (const_D _), L_mul (const_D _) (const_D _), X_pow_dvd_iff] at h
  have e := h k (by omega)
  unfold R
  rw [← map_sub, ← map_sub, ← map_sub, row_eq, row_eq, row_eq,
      show 2*(q+2) = 2*q+4 by omega, show 2*(q+1) = 2*q+2 by omega]
  convert e using 2
  push_cast
  ring

lemma column (k : ℕ) : ∃ H : Polynomial ℝ,
    mk (fun q => R (q+1) k) * (1-X)^2 = (H : PowerSeries ℝ) := by
  let f : PowerSeries ℝ := mk (fun q => R (q+1) k)
  refine ⟨trunc (k+2) (f * (1-X)^2), ?_⟩
  change f * (1-X)^2 = _
  ext n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  next h =>
    obtain ⟨i, rfl⟩ : ∃ i, n = i+2 := ⟨n-2, by omega⟩
    rw [sq, ← mul_assoc, mul_sub, mul_one, mul_sub, mul_one, map_sub, coeff_succ_mul_X,
      map_sub, map_sub, coeff_succ_mul_X, coeff_succ_mul_X]
    simp only [f, coeff_mk]
    exact row_diff (i+1) k (by omega)


/- 把 D 看作多项式，以便在实数点代入。 -/
def P (m : ℕ) : Polynomial ℝ := trunc (m/2+1) (D m)

lemma coe_P (m : ℕ) : (P m : PowerSeries ℝ) = D m := by
  ext n
  rw [P, Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  next h => simp [coeff_D, Nat.choose_eq_zero_of_lt (show m-n < n by omega)]

lemma small_P {m : ℕ} (h : m ≤ 1) : P m = 1 := by
  apply Polynomial.coe_injective ℝ
  rw [coe_P, small_D h, Polynomial.coe_one]

lemma step_P (m : ℕ) : P (m+2) = P (m+1) - Polynomial.X * P m := by
  apply Polynomial.coe_injective ℝ
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, coe_P, coe_P, coe_P, step_D]

def angle (m j : ℕ) : ℝ := (j+1 : ℝ)*Real.pi/(m+1)
def eigen (m j : ℕ) : ℝ := 2 * Real.cos (angle m j)
def wave (t : ℝ) (i : ℕ) : ℝ := Real.sin (i*t)

@[simp] lemma wave_zero (t : ℝ) : wave t 0 = 0 := by simp [wave]
@[simp] lemma wave_one (t : ℝ) : wave t 1 = Real.sin t := by simp [wave]

lemma wave_step (t : ℝ) (i : ℕ) :
    wave t (i+2) + wave t i = (2*Real.cos t) * wave t (i+1) := by
  unfold wave
  rw [Real.sin_add_sin]
  push_cast
  rw [show ((i+2 : ℝ)*t+i*t)/2 = (i+1)*t by ring,
      show ((i+2 : ℝ)*t-i*t)/2 = t by ring]
  ring

lemma wave_end (m j : ℕ) : wave (angle m j) (m+1) = 0 := by
  unfold wave angle
  rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity : (m:ℝ)+1 ≠ 0),
    ← Nat.cast_succ, Real.sin_nat_mul_pi]

lemma angle_bounds {m j : ℕ} (h : j < m) :
    0 < angle m j ∧ angle m j < Real.pi := by
  unfold angle
  refine ⟨by positivity, (div_lt_iff₀ (by positivity : (0:ℝ) < m+1)).2 ?_⟩
  rw [mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ h) Real.pi_pos

lemma eigen_inj {m i j : ℕ} (hi : i < m) (hj : j < m)
    (h : eigen m i = eigen m j) : i = j := by
  have e := Real.strictAntiOn_cos.injOn
    (show angle m i ∈ Set.Icc 0 Real.pi from
      ⟨(angle_bounds hi).1.le, (angle_bounds hi).2.le⟩)
    (show angle m j ∈ Set.Icc 0 Real.pi from
      ⟨(angle_bounds hj).1.le, (angle_bounds hj).2.le⟩)
    (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h)
  unfold angle at e
  have e' := mul_right_cancel₀ Real.pi_pos.ne'
    ((div_left_inj' (by positivity : (m:ℝ)+1 ≠ 0)).mp e)
  exact_mod_cast add_right_cancel e'

lemma eigen_pos {q j : ℕ} (h : j < q) : 0 < eigen (2*q) j := by
  have ht : angle (2*q) j < Real.pi / 2 := by
    unfold angle
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hj : (j:ℝ) + 1 ≤ q := by exact_mod_cast h
    push_cast
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right hj Real.pi_pos.le]
  have hp := (angle_bounds (m := 2*q) (j := j) (by omega)).1
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩)

lemma eval_P_wave (t : ℝ) (a : ℝ) (ha : a = 2 * Real.cos t) (hne : a ≠ 0) (m : ℕ) :
    Real.sin t * a^m * (P m).eval (a^2)⁻¹ = wave t (m+1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [small_P (m := 0) (by decide)]
  | one =>
    rw [small_P (m := 1) (by decide), Polynomial.eval_one, pow_one, mul_one]
    simpa [ha, mul_comm] using (wave_step t 0).symm
  | more m ih ih' =>
    rw [step_P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    have hw := wave_step t (m+1)
    rw [← ha, ← ih, ← ih'] at hw
    rw [show m+2+1 = m+1+2 by omega, eq_sub_of_add_eq hw]
    rw [pow_add, pow_succ]
    field_simp
    ring


lemma eval_P_root {q j : ℕ} (hj : j < q) :
    (P (2*q)).eval (eigen (2*q) j ^ 2)⁻¹ = 0 := by
  have ha := eigen_pos hj
  have hs := Real.sin_pos_of_pos_of_lt_pi
    (angle_bounds (m := 2*q) (j := j) (by omega)).1 (angle_bounds (by omega)).2
  have e := eval_P_wave (angle (2*q) j) (eigen (2*q) j) rfl ha.ne' (2*q)
  rw [wave_end] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hs.ne' (pow_ne_zero _ ha.ne'))

/- 在 q 个互异的根和原点处插值，得到分母的实因式分解。 -/
lemma factor_P (q : ℕ) : P (2*q) = ∏ j ∈ range q,
    (1 - Polynomial.C (eigen (2*q) j ^ 2) * Polynomial.X) := by
  let z := fun j => (eigen (2*q) j ^ 2)⁻¹
  have h0 : 0 ∉ (range q).image z := by
    intro h
    obtain ⟨j, hj, he⟩ := mem_image.mp h
    have hp := eigen_pos (mem_range.mp hj)
    exact (inv_ne_zero (pow_ne_zero 2 hp.ne')) he
  have hi : Set.InjOn z ↑(range q) := by
    intro i hi j hj h
    have ai := mem_range.mp hi
    have aj := mem_range.mp hj
    apply eigen_inj (m := 2*q) (by omega) (by omega)
    have he := inv_injective h
    exact (sq_eq_sq₀ (eigen_pos ai).le (eigen_pos aj).le).mp he
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _
    (insert 0 ((range q).image z))
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_coe, coe_P,
        coeff_zero_eq_constantCoeff_apply, const_D, Polynomial.eval_prod]
      simp
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      rw [eval_P_root (mem_range.mp hj), Polynomial.eval_prod]
      symm
      apply prod_eq_zero hj
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, mul_inv_cancel₀
            (pow_ne_zero _ (eigen_pos (mem_range.mp hj)).ne'), sub_self]
  · rw [card_insert_of_notMem h0, card_image_of_injOn hi, card_range]
    apply max_lt
    · unfold P
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact natDegree_trunc_lt _ _
    · apply Nat.lt_succ_of_le
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ range q, 1 := by
          apply sum_le_sum
          intro j _
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        _ = q := by simp

def factor (a : ℝ) : PowerSeries ℝ := 1 - C a * X

@[simp] lemma const_factor (a : ℝ) : constantCoeff (factor a) = 1 := by simp [factor]

lemma factor_D (q : ℕ) : D (2*q) = ∏ j ∈ range q, factor (eigen (2*q) j ^ 2) := by
  rw [← coe_P, factor_P, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, factor]

lemma geom (a : ℝ) : (factor a)⁻¹ = mk (fun k => a^k) := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one (by simp : constantCoeff (factor a) ≠ 0)).2
  rw [mul_comm, factor, sub_mul, one_mul, mul_assoc]
  ext k
  cases k with
  | zero => rw [map_sub, coeff_mk, coeff_C_mul, coeff_zero_X_mul, coeff_zero_one]; simp
  | succ k =>
    rw [map_sub, coeff_mk, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_one,
      if_neg (Nat.succ_ne_zero _), pow_succ', sub_self]

lemma L_factor (a : ℝ) : 1 - L (factor a) = mk (fun k => a^k) := by
  have he : E (factor a) = factor a - 1 := by
    unfold E factor
    rw [map_sub, derivative_one, Derivation.leibniz, derivative_C, derivative_X,
        smul_eq_mul, smul_eq_mul]
    ring
  rw [L, he, sub_mul, PowerSeries.mul_inv_cancel _ (by simp), one_mul,
    sub_sub_cancel, geom]

lemma sum_L (f : ℕ → ℝ) (q : ℕ) :
    (q : PowerSeries ℝ) - L (∏ j ∈ range q, factor (f j)) =
      ∑ j ∈ range q, mk (fun k => f j ^ k) := by
  induction q with
  | zero => simp [L, E]
  | succ q ih =>
    rw [prod_range_succ, sum_range_succ, L_mul (by simp [map_prod]) (by simp),
      ← ih, ← L_factor, Nat.cast_succ]
    ring

lemma R_eq (q k : ℕ) : R q k = ∑ j ∈ range q, eigen (2*q) j ^ (2*k) := by
  rw [R, row_eq, factor_D, sum_L (fun j => eigen (2*q) j ^ 2), map_sum]
  simp only [coeff_mk, pow_mul]


lemma cosine (q k : ℕ) : R q k =
    2^(2*k) * ∑ j ∈ range q, Real.cos (((j:ℝ)+1)*Real.pi/(2*q+1))^(2*k) := by
  rw [R_eq, mul_sum]
  simp only [eigen, angle, Nat.cast_mul, Nat.cast_ofNat, mul_pow]

/- 路径图两端以零延拓。对每个角，正弦向量都是邻接矩阵的特征向量。 -/
open scoped Classical

def A (m : ℕ) := (SimpleGraph.pathGraph m).adjMatrix ℝ

def V (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => wave (angle m j) (i.val+1)

lemma next_sum (m i j : ℕ) (hi : i < m) :
    (∑ n ∈ range m, if i+1 = n then wave (angle m j) (n+1) else 0) =
      wave (angle m j) (i+2) := by
  simp only [sum_ite_eq, mem_range]
  split
  · rfl
  next h =>
    rw [show i+2 = m+1 by omega, wave_end]

lemma prev_sum (m i : ℕ) (t : ℝ) (hi : i < m) :
    (∑ n ∈ range m, if n+1 = i then wave t (n+1) else 0) = wave t i := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.succ.injEq]
    rw [sum_ite_eq', if_pos (mem_range.mpr (by omega))]

lemma AV (m : ℕ) (i j : Fin m) :
    (A m * V m) i j = eigen m j * V m i j := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ n : Fin m, ((if i.val+1 = n.val then wave (angle m j) (n.val+1) else 0) +
          (if n.val+1 = i.val then wave (angle m j) (n.val+1) else 0)) := by
        apply sum_congr rfl
        intro n _
        simp only [A, V, Matrix.of_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
        split_ifs <;> first | omega | simp_all
    _ = _ := by
        rw [sum_add_distrib, Fin.sum_univ_eq_sum_range
          (fun n => if i.val+1 = n then wave (angle m j) (n+1) else 0),
          Fin.sum_univ_eq_sum_range
          (fun n => if n+1 = i.val then wave (angle m j) (n+1) else 0),
          next_sum _ _ _ i.isLt, prev_sum _ _ _ i.isLt]
        exact wave_step _ _

lemma unit_V (m : ℕ) : IsUnit (V m) := by
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  apply Module.End.eigenvectors_linearIndependent' (A m).toLin' (fun j : Fin m => eigen m j)
  · intro i j h
    exact Fin.ext (eigen_inj i.isLt j.isLt h)
  intro j
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    ext i
    exact AV m i j
  · intro h
    let i : Fin m := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    have eq : wave (angle m j) (0+1) = 0 := congrFun h i
    rw [wave_one] at eq
    exact (Real.sin_pos_of_pos_of_lt_pi (angle_bounds j.isLt).1
      (angle_bounds j.isLt).2).ne' eq

lemma trace_A (m n : ℕ) :
    Matrix.trace (A m ^ n) = ∑ j ∈ range m, eigen m j ^ n := by
  let e : Fin m → ℝ := fun j => eigen m j
  have h : SemiconjBy (V m) (Matrix.diagonal e) (A m) := by
    change V m * Matrix.diagonal e = A m * V m
    ext i j
    rw [Matrix.mul_diagonal, AV, mul_comm]
  obtain ⟨u, hu⟩ := unit_V m
  rw [← hu] at h
  have hp : (u : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal e ^ n =
      A m ^ n * (u : Matrix (Fin m) (Fin m) ℝ) := h.pow_right n
  calc
    _ = Matrix.trace ((A m ^ n * ↑u) * ↑u⁻¹) := by rw [mul_assoc, u.mul_inv, mul_one]
    _ = Matrix.trace (Matrix.diagonal e ^ n) := by
      rw [← hp, Matrix.trace_mul_cycle, u.inv_mul, one_mul]
    _ = _ := by
      rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
      exact Fin.sum_univ_eq_sum_range (fun j => eigen m j ^ n) m

lemma walks_eq (m k : ℕ) : (walks m k : ℝ) = ∑ j ∈ range m, eigen m j ^ (2*k) := by
  rw [← trace_A]
  simp only [walks, A, Matrix.trace, Matrix.diag_apply, Nat.cast_sum,
    SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]


/- 互补角对应的特征值互为相反数，对偶次幂和的贡献相等。 -/
lemma reflect_eigen {q j : ℕ} (h : j < q) :
    eigen (2*q) (q+j) = -eigen (2*q) (q-1-j) := by
  have ht : angle (2*q) (q+j) = Real.pi - angle (2*q) (q-1-j) := by
    unfold angle
    rw [Nat.cast_sub (by omega : j ≤ q-1), Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    field_simp
    ring
  rw [eigen, eigen, ht, Real.cos_pi_sub, mul_neg]

lemma twice (q k : ℕ) : 2*R q k = walks (2*q) k := by
  rw [walks_eq, R_eq]
  have hs : ∑ j ∈ range (2*q), eigen (2*q) j ^ (2*k) =
      (∑ j ∈ range q, eigen (2*q) j ^ (2*k)) +
      ∑ j ∈ range q, eigen (2*q) (q+j) ^ (2*k) := by
    simpa only [← two_mul] using
      sum_range_add (fun j => eigen (2*q) j ^ (2*k)) q q
  rw [hs, two_mul]
  congr 1
  rw [← sum_range_reflect (fun j => eigen (2*q) j ^ (2*k)) q]
  apply sum_congr rfl
  intro j hj
  rw [reflect_eigen (mem_range.mp hj), pow_mul, pow_mul, neg_sq]

end
end A185095

theorem OMA.solution : type_of% @OMA.S_oeis_a185095_c2.main := by
  exact ⟨fun q k _ => A185095.cosine q k, A185095.column, fun q k _ => A185095.twice q k⟩

